/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

import Lean

/-!
# Statement-equivalence and axiom audit

`lake env lean --run scripts/CheckStatements.lean comparator.json [SupplementModule]` loads the two
modules named in `comparator.json` (`challenge_module`, `solution_module`) into separate
environments and checks, for every name in `theorem_names`:

* the name is a theorem in both modules;
* its statement is the same term in both (`Expr` equality up to bound-variable names);
* every project-local constant the statement depends on, transitively, has the same kind,
  the same type and, for definitions, the same value on both sides (constructors and structure
  projections included);
* the solution-side proof depends only on `permitted_axioms`; the challenge side may
  additionally use `sorryAx`.

If a supplement module is given, every theorem declared in it is audited as well. Such theorems
are not part of the comparator challenge, so the check is: the elaborated statement refers to
no project-local constant other than definitions of the challenge module, each identical to its
challenge-side counterpart (so the statement can be read with the challenge file alone), and
the proof depends only on `permitted_axioms`.

It finally audits the claim made in the headers of the computational modules (`constructiveCore`
below): every declaration there is free of `Classical.choice` and `Quot.sound`, i.e. uses no
axiom other than `propext`.  (The three standard axioms enter the exported theorems only
through Lean's core `Rat` on the public `Defs`/`Bridge` side.)

It is a dependency-free stand-in for the statement-matching half of `leanprover/comparator`:
it fails as soon as `Challenge.lean`, `AllRFussCatalan/Defs.lean` and `Solution.lean` drift
apart, or a new axiom appears.  It is **not** a replacement for the comparator's sandboxed
kernel replay; `leanchecker --fresh Solution` covers the replay half.
-/

open Lean

/-- Constants of the Lean distribution are the same on both sides. -/
def isCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  | none => false

/-- Project-local constants reachable from `e`. -/
partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut acc := acc
  for c in e.getUsedConstants do
    if acc.contains c || isCore env c then continue
    acc := acc.insert c
    match env.find? c with
    | some ci =>
      acc := reach env ci.type acc
      match ci with
      | .defnInfo d => acc := reach env d.value acc
      | .inductInfo i =>
        for ctor in i.ctors do
          if let some cc := env.find? ctor then
            acc := reach env cc.type (acc.insert ctor)
      | _ => pure ()
    | none => pure ()
  return acc

def kind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- `none` if the two declarations agree, otherwise what differs. -/
def mismatch (a b : ConstantInfo) : Option String :=
  if kind a != kind b then some s!"kind ({kind a} vs {kind b})"
  else if a.levelParams != b.levelParams then some "universe parameters"
  else if a.type != b.type then some "type"
  else match a, b with
    | .defnInfo x, .defnInfo y => if x.value != y.value then some "value" else none
    | .inductInfo x, .inductInfo y =>
      if x.ctors != y.ctors || x.numParams != y.numParams || x.numIndices != y.numIndices then
        some "inductive signature"
      else none
    | .axiomInfo _, .axiomInfo _ => some "is an axiom"
    | .opaqueInfo _, .opaqueInfo _ => some "is opaque"
    | _, _ => none

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv f := modify f

/-- Modules whose headers claim "no `Classical.choice`, no `Quot.sound`". -/
def constructiveCore : List Name :=
  [`AllRFussCatalan.RatQ, `AllRFussCatalan.FPS, `AllRFussCatalan.LagrangeBurgers,
   `AllRFussCatalan.QuasimodularRing, `AllRFussCatalan.ColumnsK1ToK8]

/-- Does `n` depend on an axiom other than `propext`?  Memoised over the whole environment. -/
partial def usesChoiceOrQuot (env : Environment) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get)[n]? then return b
  modify (·.insert n false)
  let some ci := env.find? n | return false
  let mut deps := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
  if let .inductInfo i := ci then deps := deps ++ i.ctors.toArray
  let mut b := match ci with
    | .axiomInfo _ => n != ``propext
    | _ => false
  for c in deps do
    if b then break
    if ← usesChoiceOrQuot env c then b := true
  modify (·.insert n b)
  return b

def axiomsOf (env : Environment) (n : Name) : List String :=
  ((collectAxioms n : StateM Environment (Array Name)).run' env).toList.map toString
    |>.mergeSort (· < ·)

public def main (args : List String) : IO UInt32 := do
  let (cfgPath, supMod?) ← match args with
    | [c] => pure (c, none)
    | [c, m] => pure (c, some m)
    | _ =>
      IO.eprintln "usage: lake env lean --run scripts/CheckStatements.lean <comparator.json> [SupplementModule]"
      return 2
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile cfgPath))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let permitted ← IO.ofExcept (cfg.getObjValAs? (Array String) "permitted_axioms")
  let chalMod ← IO.ofExcept (cfg.getObjValAs? String "challenge_module")
  let solMod ← IO.ofExcept (cfg.getObjValAs? String "solution_module")
  initSearchPath (← findSysroot)
  let load (m : String) : IO Environment :=
    importModules #[{ module := m.toName }] {} (trustLevel := 1024)
  let envC ← load chalMod
  let envS ← load solMod
  let mut bad := 0
  let mut seen : NameSet := {}
  for s in names do
    let n := s.toName
    let (some c, some d) := (envC.find? n, envS.find? n)
      | IO.println s!"FAIL  {n}: missing from {chalMod} or {solMod}"; bad := bad + 1; continue
    let mut errs : Array String := #[]
    unless c matches .thmInfo _ do errs := errs.push s!"not a theorem in {chalMod}"
    unless d matches .thmInfo _ do errs := errs.push s!"not a theorem in {solMod}"
    if c.type != d.type then errs := errs.push "statements differ"
    if c.levelParams != d.levelParams then errs := errs.push "universe parameters differ"
    let depsC := reach envC c.type {}
    let depsS := reach envS d.type {}
    for x in depsC do
      unless depsS.contains x do errs := errs.push s!"{x} is used only on the {chalMod} side"
    for x in depsS do
      unless depsC.contains x do errs := errs.push s!"{x} is used only on the {solMod} side"
      seen := seen.insert x
      if let (some a, some b) := (envC.find? x, envS.find? x) then
        if let some what := mismatch a b then errs := errs.push s!"{x}: {what} differs"
    let axC := axiomsOf envC n
    let axS := axiomsOf envS n
    for a in axS do
      unless permitted.contains a do errs := errs.push s!"forbidden axiom {a} in {solMod}"
    for a in axC do
      unless permitted.contains a || a == "sorryAx" do
        errs := errs.push s!"forbidden axiom {a} in {chalMod}"
    if errs.isEmpty then
      IO.println s!"ok    {n}  ({depsS.size} local dependencies; axioms {axS})"
    else
      bad := bad + 1
      IO.println s!"FAIL  {n}"
      for e in errs do IO.println s!"        {e}"
  -- supplementary theorems: stated purely in the vocabulary of the challenge module
  let mut supCount := 0
  if let some supMod := supMod? then
    let envX ← load supMod
    let supName := supMod.toName
    let mut sup : Array Name := #[]
    for (n, ci) in envX.constants.toList do
      let some idx := envX.getModuleIdxFor? n | continue
      if envX.header.moduleNames[idx.toNat]! == supName && (ci matches .thmInfo _) && !n.isInternal then
        sup := sup.push n
    for n in sup.qsort (fun a b => a.toString < b.toString) do
      let some ci := envX.find? n | continue
      supCount := supCount + 1
      let mut errs : Array String := #[]
      if names.contains n.toString then errs := errs.push "also listed in the comparator configuration"
      let deps := reach envX ci.type {}
      for x in deps do
        match envC.find? x, envX.find? x with
        | some a, some b =>
          if let some what := mismatch a b then
            errs := errs.push s!"{x}: {what} differs from {chalMod}"
        | _, _ => errs := errs.push s!"{x} is not a definition of {chalMod}"
      let ax := axiomsOf envX n
      for a in ax do
        unless permitted.contains a do errs := errs.push s!"forbidden axiom {a}"
      if errs.isEmpty then
        IO.println s!"ok    {n}  (supplementary; {deps.size} {chalMod} definitions; axioms {ax})"
      else
        bad := bad + 1
        IO.println s!"FAIL  {n}  (supplementary)"
        for e in errs do IO.println s!"        {e}"
    if supCount == 0 then
      IO.println s!"FAIL  no theorem found in supplement module {supMod}"
      bad := bad + 1
  -- constructive-core audit
  let mut memo : Std.HashMap Name Bool := {}
  let mut total := 0
  let mut offenders : Array Name := #[]
  for (n, _) in envS.constants.toList do
    let some idx := envS.getModuleIdxFor? n | continue
    unless constructiveCore.contains envS.header.moduleNames[idx.toNat]! do continue
    total := total + 1
    let (b, memo') := (usesChoiceOrQuot envS n).run memo
    memo := memo'
    if b then offenders := offenders.push n
  if total == 0 then
    IO.println "FAIL  constructive core: no declarations found (module list out of date?)"
    bad := bad + 1
  else if offenders.isEmpty then
    IO.println s!"ok    constructive core: {total} declarations in {constructiveCore.length} \
      modules use no axiom other than propext"
  else
    bad := bad + 1
    IO.println s!"FAIL  constructive core: {offenders.size} of {total} declarations use \
      Classical.choice or Quot.sound, e.g. {offenders.toList.take 5}"
  if bad == 0 then
    IO.println s!"{names.size} statements identical in {chalMod} and {solMod}; \
      {seen.size} supporting declarations identical; axioms within {permitted}."
    if supCount > 0 then
      IO.println s!"{supCount} supplementary statements use only {chalMod} definitions; \
        axioms within {permitted}."
    return 0
  else
    IO.println s!"{bad} check(s) failed."
    return 1
