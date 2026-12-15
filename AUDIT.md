# Audit report

**Subject.** The Lean 4 formalisation and the mathematics of this repository, as of the initial
commit `85ca959`, audited on 2026-12-15 before publication.

**Nature of this audit.** An automated, AI-assisted audit carried out at the maintainer's
request. It is not human peer review, and `formalization.yaml` keeps `review.status:
self-assessed` for that reason. Everything below is reproducible with `scripts/check.sh`.

**Bottom line.**

- The formal content is sound. The project builds on stock Lean 4.36.0 with no dependencies;
  every exported theorem is proved without `sorry`, `native_decide` or extra axioms; an
  independent kernel replay succeeds; the statements in `Challenge.lean` and `Solution.lean`
  are identical terms; and Palomar's preflight pipeline (`leanprover/comparator` plus two
  external kernels) passes with no warnings.
- The theorem statements say what the documentation claims they say. Every definition and
  statement was re-derived by hand and re-computed by an independent exact-arithmetic
  implementation. **No mathematical error was found.**
- The identification with Hanna's series, which the repository does not formalise, was made
  precise and checked exactly against a direct solution of Hanna's equation and against both
  OEIS triangles. It holds on everything tested.
- The weaknesses were in how far the formal statements backed the prose. The headline word
  "sharp" for the Δ onset rested on existence statements only; three structural facts lived
  only in internal modules or in prose. These gaps are now closed by five supplementary
  theorems in `Supplement.lean`. `Challenge.lean`, `Solution.lean` and `comparator.json` are
  byte-identical to the audited commit: the twelve-theorem challenge was not touched.
- Some items need a decision by the author before announcement; they are listed in
  [section 5](#5-open-items-for-the-author).

---

## 1. What was checked

| # | Check | Result |
|---|---|---|
| 1 | Clean `lake build`, toolchain `leanprover/lean4:v4.36.0`, no Lake packages | Pass. The only warnings are the intended `sorry`s of `Challenge.lean`. |
| 2 | Axioms of every exported theorem (`collectAxioms`), challenge and supplementary | Exactly `propext`, `Classical.choice`, `Quot.sound` for each. |
| 3 | `lake env leanchecker --fresh` on `Solution` and on `Supplement` (kernel replay with all imports) | Pass. |
| 4 | Escape hatches in proof sources: `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option` | None. |
| 5 | `Challenge.lean` definitions versus `AllRFussCatalan/Defs.lean` | Identical, textually (172 lines) and as elaborated terms. |
| 6 | Statement equivalence `Challenge` ↔ `Solution` | All 12 statements and all 85 supporting declarations are the same terms up to bound-variable names. Three negative controls (altered definition, altered constant in a statement, missing theorem) are each detected. |
| 6a | Supplementary statements (`Supplement.lean`) | Each elaborated statement refers to nothing outside the Lean core library and the definitions of `Challenge.lean`, each identical to its `Challenge` counterpart. Negative control (a statement using a locally defined constant) is detected. |
| 7 | Header claims of the computational modules ("no `Classical.choice`, no `Quot.sound`") | Confirmed: all 2041 declarations of `RatQ`, `FPS`, `LagrangeBurgers`, `QuasimodularRing`, `ColumnsK1ToK8` use no axiom other than `propext`. Negative control (adding `Bridge` to the list) is detected. |
| 8 | `formalization.yaml` against the v0.4 JSON schema it references | Valid. |
| 9 | Hand re-derivation of every definition and every theorem statement | Consistent; see [section 3](#3-statement-by-statement-review). |
| 10 | Independent exact-arithmetic verification (`verification/verify.py`, 43 checks) | All pass, including a negative control. |
| 11 | Bibliographic data, OEIS identifiers and dates, MSC codes | The two OEIS entries were fetched and agree (equations, author, June and July 2022, data). The three journal citations agree with the standard records as known to the auditor; they were not re-fetched. |
| 12 | Conventions that silently change meaning in Lean (`x / 0 = 0` in `Rat`, truncated subtraction in `Nat`) | Every division is by a non-zero literal, factorial or successor; every `Nat` subtraction is guarded by its hypothesis or loop bound. |
| 13 | Palomar preflight (`.github/workflows/palomar-preflight.yml`) on the pull request | Pass. See below. |

Checks 1–7 are automated in `scripts/check.sh` and run in CI (`.github/workflows/ci.yml`).

**Palomar preflight.** The pipeline was observed through its runs on the pull request of this
audit. It checks source requirements (every Lean file is a module, at most 10000 lines), the
`formalization.yaml` contract and the licence, audits the provenance of the challenge file,
runs `leanprover/comparator` in a sandbox, and replays the build in two further kernels.

- With the five new theorems placed in `Challenge.lean` (commit `18e9a78`, 17 names in
  `comparator.json`), the comparator reported "Lean default kernel accepts the solution" and
  both external kernels accepted (`nanoda`; `con-ron`, 5242 declarations). The run passed with
  one warning: *configured Challenge source exceeds the preferred 32 KiB / 300-line review
  surface* (350 lines).
- The five theorems were therefore moved to `Supplement.lean` and the original 297-line
  challenge restored. They have thus been accepted by the official comparator once, and are
  now covered by checks 2, 3 and 6a instead.
- In the final layout (commit `6947532`) the pipeline passes with no warnings and no errors:
  the challenge is 297 lines, the comparator accepts the 12 names, and `nanoda` and `con-ron`
  (4138 declarations) accept. Note that these two kernels now replay only what `Solution`
  imports. The supplementary proofs were replayed by them in the `18e9a78` run, and are
  replayed on every run of `scripts/check.sh` by `leanchecker --fresh Supplement`.

**Not checked.**

- The two `related_formalizations` links in `formalization.yaml` (`Foundation-0/math0`,
  `lflowers01/oeis-a355350`) and the descriptions given of them were not verified.
- Novelty. Whether the results are new was not assessed; see section 5.

---

## 2. Findings

Severity: **A** affects what can be claimed; **B** accuracy of documentation or metadata;
**C** hygiene.

| # | Sev. | Finding | Status |
|---|---|---|---|
| 1 | A | **"Sharp Δ onset" was not formally backed.** Theorems 4a/4b are existence statements: *some* weight-10 `P` exists with the stated coefficients. Nothing proved that the sums `ℚE₁₂ + ℚΔ + θ(M̃₁₀)` and `ℚE₁₂ + ℚΔ + E₂M̃₁₀` are direct, so "the Δ-coefficient" was not shown to be well defined, and a decomposition with Δ-coefficient 0 was not excluded. | **Fixed.** New supplementary Theorems 4c (both sums are direct) and 4d (columns `k ≤ 12` have weight `≤ 10`; the weight-12 slice of column 13 is `(1/13)Ψ₁₃,₆`; every decomposition has exactly the stated coefficients). |
| 2 | A | **The bridge to Hanna's series was never stated.** The README said the families "reduce under the Lagrange flow" without a formula, so a reader could not tell what the formal theorems imply about `T_r(n, k)`. | **Documented and tested, still not formalised.** The README now states `A_r(x,y) = Σ_k F_{r,k}(x)·(xy/(x;x)³_∞)^k` with a four-step derivation and marks which steps are formal. `verification/` checks it exactly. See [section 4](#4-the-unformalised-bridge). |
| 3 | B | **The parameter `r` in Theorems 4a/4b is vacuous.** The top-weight slice of an odd column carries `β_k(r)⁰ = 1`, so it does not depend on `r`; "for all `r`" adds nothing beyond `r = 0`. | **Fixed.** Theorem 4d states the slice explicitly as an `r`-free element; the README explains the mechanism. |
| 4 | B | **Two natural complements give two different Δ-coefficients** (`−109967/150450048000` and `+32539/40120012800`). The documentation presented both as "the" coefficient without saying why they differ. | **Fixed** in the README (the coefficient is relative to the chosen complement; 4c makes each well defined; both are non-zero). |
| 5 | B | **The link between Theorem 1b and Theorem 3c was only internal.** That the seed is `(1−u)⁻¹ + E` with gap exactly 3 and `E₃ = Σ₁` (which is why the threshold law applies with `g = 3` and why `3rΣ₁²` appears at `k = 6`) was proved in `QuasimodularRing.lean` but not exported. | **Fixed.** New Theorem 3f. |
| 6 | B | **"Root collapse" was shown only at `k = 5, 6`**, where the two identities of Theorem 3d are restatements of `β_k`. The actual law is universal. | **Fixed.** New Theorem 3e: `Ψ_{k,1} = −(k/24)E₂` for all `k`, hence the Σ₁-coefficient of column `k ≥ 3` is `β_k(r)^{k−3}/(k−3)!` for all `r`. |
| 7 | B | **Theorem 3d proves that `r = s/k − 1` are roots of `C_k`, not that they are the only roots**, while the prose says "the `k − 1` simple roots". | **Fixed.** New Theorem 3g (`C_k(r) = 0` iff `r = s/k − 1`, `0 ≤ s < k − 1`). |
| 8 | B | `qModToQPoly` was called an "exact isomorphism". It is an injective homomorphism from the polynomial ring into the larger function space `QPoly`. | **Fixed** in README and `formalization.yaml`. |
| 9 | B | `QPoly := Mon → Rat` is the power-series completion `ℚ[[E₂,E₄,E₆]]`, but the README spoke of "formal polynomials" that "specialise automatically" under evaluation. Evaluation at q-series is defined on polynomials only. | **Fixed.** The README now says that every element occurring in a statement has bounded weight, hence is a polynomial, and that this is what transfers. |
| 10 | C | The properties the documentation advertises about `Challenge.lean` (297 lines, within the pipeline's preferred 300-line review surface; same theorem list as `Solution.lean`, `comparator.json` and `formalization.yaml`) were maintained by hand. | **Fixed.** `scripts/check.sh` enforces them. |
| 11 | C | The root module `AllRFussCatalan.lean` did not import `Defs` and `Bridge` and was not a default Lake target, so `lake build` did not compile it. | **Fixed.** |
| 12 | C | No self-contained CI: the only workflow delegates to an external repository. | **Fixed.** `scripts/check.sh` and `.github/workflows/ci.yml`. |
| 13 | C | Leftover working notes in comments (`FPS.lean`: "— wait, …", "ONE-LINE PROOF!!") and an undefined internal label ("Mystery A") in three places. | **Fixed** (comments only; no proof text changed). |
| 14 | C | Inconsistent copyright headers. `ColumnsK1ToK8.lean` reads "Foundation-0 / math0 contributors"; `RatQ.lean`, `FPS.lean`, `LagrangeBurgers.lean`, `QuasimodularRing.lean` and `AllRFussCatalan.lean` have none; the rest read "Ahraz Arifuddin". | **Open.** Attribution is the author's call; see section 5. |
| 15 | C | `ColumnsK1ToK8.lean` also contains the `k = 13` certificates, which its name does not suggest. | **Open**, cosmetic. Not renamed to avoid churn. |

Two problems were introduced and then corrected during the audit itself, and are recorded for
transparency. The statement checker was first committed as a plain Lean script, which Palomar's
source requirements reject (every Lean file must be a module); it is now a module and
`scripts/check.sh` guards the rule. And the five new theorems were first added to
`Challenge.lean`, which pushed it past the preferred review surface as described in section 1.

Observation, not a defect: several results are proved internally and not exported, among them
the inviscid Burgers PDE for the flow, the S-transform shift law, the Lagrange–Bürmann formula
for the flow, and the all-orders binomial expansion behind Theorem 1b
(`AllRFussCatalan/LagrangeBurgers.lean`). They could be exported later at little cost.

---

## 3. Statement-by-statement review

Notation: `β_k(r) = rk + (k+2)/2`; `C_k(r) = (1/k)·binom((r+1)k, k−1)`;
`h(t) = Σ_m c_m t^m / (4^m (2m+1)!)`; `Ψ_{k,j} = [t^j] h(t)^{−k}`.

**Definitions.** `fussCatalan r (k+1) = fallingFact((r+1)(k+1), k) / k! / (k+1)` is `C_{k+1}(r)`.
`negBinomCoeff a n = binom(a+n−1, n) = [u^n](1−u)^{−a}`. `FPS.rpowFPS r F = exp(r·log F)`, which
is the binomial series when `F₀ = 1`; `IsLagrangeFlow` requires `F₀ = 1`. `QPoly.theta` is
written as a "pull" formula for the coefficient of `E₂^a E₄^b E₆^c`; expanding
`θ(E₂^a E₄^b E₆^c)` with Ramanujan's system and collecting the four source monomials gives
exactly the four summands of the definition (also tested against a direct "push"
implementation on random inputs). `E12 = (441E₄³ + 250E₆²)/691` and `Delta = (E₄³ − E₆²)/1728`
are the standard normalisations; the q-expansions `1 + (65520/691)Σσ₁₁(n)qⁿ` and `Στ(n)qⁿ` are
confirmed numerically. `Σ₁ = (1−E₂)/24`, `Σ₃ = (E₄−1)/240`, `Σ₅ = (1−E₆)/504` are the divisor
sums `Σσ_j(n)qⁿ`.

**1a.** Correct as stated. The hypothesis `Φ₀ = 1` is needed. The group law is stated in the
form: if `F_s` is the `s`-flow of `Φ` and `F_{r+s}` its `(r+s)`-flow, then `F_{r+s}` is the
`r`-flow of `F_s`.

**1b.** Re-derived from Lagrange inversion, `[u^k]F = (1/k)[t^{k−1}] Φ'(t)Φ(t)^{rk}` with
`Φ = P + E`, `P = (1−t)^{−1}`. The part linear in `E` is `(1/k)[t^{k−1}] d/dt(E·P^{rk}) =
[t^k](E·P^{rk})`, the stated convolution. The quadratic part is
`(1/k)[t^{k−1}](rk·E'E·P^{rk−1} + binom(rk,2)·P'P^{rk−2}E²)`; at `k = 2g` the second term has
order `2g > k−1` and the first contributes `(1/k)·rk·g·E_g² = g r E_g²`. Cubic terms have order
`≥ 3g − 1 > 2g − 1`. The statement is exact, and the hypothesis `1 ≤ g` is needed.

**2a.** Correct. It is stated for all of `QPoly`, which is stronger than needed.

**2b.** Correct. Not vacuous: `J_m = Σ_n (−1)^n (2n+1)^{2m+1} q^{n(n+1)/2}` satisfies both
hypotheses in `ℚ[[q]]` (tested for `m ≤ 7` to `q^40`).

**2c.** Re-derived. With `w = log F`, the flow equation `F = Φ(uF^r)` and `Φ∘g₀ = exp` give
`u = g₀(w)e^{−rw}`, and Lagrange–Bürmann yields
`[u^k]e^w = (1/k)[w^{k−1}] e^w (w / (g₀(w)e^{−rw}))^k = (1/k)[w^{k−1}] e^{β_k w} h(w²)^{−k}`,
which is `masterFormula`. The shift `(k+2)/2` in `β_k` is `1 + k/2` from `e^w` and `e^{−w/2}`.

**2d.** Follows from 2c once `Ψ_{k,j}` is homogeneous of weight `2j` (`c_m` has weight `2m`).
On `β_k(r) = 0`, that is `r = −1/2 − 1/k`, only `j = (k−1)/2` survives, which exists only for
odd `k`.

**3a, 3b.** All coefficients re-computed independently at 57 values of `r` (the polynomials in
`r` have degree at most 7).

**3c.** Both identities re-computed. The first is Ramanujan's `Σ₁² = Σ₁/12 − θΣ₁/2 + 5Σ₃/12`.

**3d.** Correct. Its first two clauses are algebraic identities about `β₅`, `β₆` only; their
meaning comes from 3a/3b and now from 3e.

**3e (supplementary).** `c₁ = E₂`, so `h = 1 + (E₂/24)t + …` and `Ψ_{k,1} = −(k/24)E₂`. The weight-2
slice of `F_{r,k}` is then `β_k^{k−3}/(k−3)! · (−E₂/24)`, and `−E₂/24` is the weight-2 slice of
`Σ₁`. Among `1, Σ₁, θΣ₁, Σ₃, θ²Σ₁, θΣ₃, Σ₅, …` only `Σ₁` has a weight-2 component, so this is
the Σ₁-coefficient of the closed forms.

**3f (supplementary).** `E = Φ − (1−u)^{−1}` has `E₀ = E₁ = E₂ = 0`, `E₃ = Σ₁ ≠ 0`. With 1b at `g = 3`
this gives `F_{r,6} = C₆(r) + [u⁶]((1−u)^{−6r}E) + 3rΣ₁²`, the starting point of 3c.

**3g (supplementary).** `C_k(r)·k!` is the product of the `k−1` linear factors `(r+1)k − s`,
`0 ≤ s ≤ k−2`; a product of rationals vanishes iff a factor does.

**4a, 4b.** Both decompositions were recomputed from scratch as 7×7 linear systems over ℚ in
the monomial basis of weight 12, with determinants `−175/2985984` and `−1/1728`. The solutions
reproduce all four published coefficients and the weight-10 certificates `P`, `Q` used in the
Lean proofs. As a further consistency check, the `E₁₂`-coefficient of decomposition 1 must
equal the value of the slice at `q = 0` (where `Δ` and `θP` vanish), and it does:
`231/54525952 = 231/(13·2²²)`.

**4c (supplementary).** Dimension count: weight 12 has 7 monomials, weight 10 has 5, and `2 + 5 = 7`.
`θ(M̃₁₀)` is the complement in the Kaneko–Zagier decomposition `M̃₁₂ = M₁₂ ⊕ θ(M̃₁₀)`, and
`E₂M̃₁₀` is the complement given by the degree in `E₂`. The Lean proof evaluates the hypothesis
at the 7 monomials and solves the resulting linear system.

**4d (supplementary).** Combines 2d (weight bound and slice formula), 4a/4b (existence) and 4c
(uniqueness).

---

## 4. The unformalised bridge

**Claim.** For every rational `r`, with `F_{r,k}(x)` the Master Formula evaluated at the
Eisenstein series in `q = x`,

```
A_r(x, y) = Σ_{k≥0} F_{r,k}(x) · ( x y / (x; x)_∞³ )^k
```

so column `k` of Hanna's triangle has generating function `x^k F_{r,k}(x) / (x; x)_∞^{3k}`.

**Derivation.** Put `A = e^w`. Pairing `m ↔ −1−m` in the bilateral sum gives

```
Σ_m (−1)^m x^{m(m+1)/2} e^{mw} = e^{−w/2} Σ_{m≥0} J_m(x) · w^{2m+1} / (4^m (2m+1)!),
J_m(x) = Σ_{n≥0} (−1)^n (2n+1)^{2m+1} x^{n(n+1)/2}.
```

Jacobi's identity gives `J₀ = (x;x)³_∞`, hence `8θJ₀ = (E₂−1)J₀`; and
`(2n+1)² = 8·n(n+1)/2 + 1` gives `J_{m+1} = 8θJ_m + J_m`. Theorem 2b then yields
`J_m = c_m J₀`, so the right-hand side is `J₀·g₀(w)`. Hanna's equation becomes
`g₀(log A) = u·A^r` with `u = xy/J₀`. Applying `Φ` (Theorem 2c) gives `A = Φ(u·A^r)`, so `A` is
the Lagrange flow of `Φ` in the variable `u`, whose coefficients are the Master Formula.

**Which steps are formal.** Theorem 2b (the ladder, abstractly) and Theorem 2c (seed and flow).
Not formal: the bilateral rearrangement, Jacobi's identity, Ramanujan's system for the actual
Eisenstein q-series, and the substitution `u = xy/J₀(x)` in `ℚ[[x, y]]`.

**Evidence** (`verification/verify.py`, exact rational arithmetic, no shared code with Lean):

- Hanna's equation is solved directly, coefficient by coefficient, and reproduces OEIS A355350
  and A355360 (rows 0–12 of each).
- For `r ∈ {0, 1, 2, 3, −1, −2, 1/2, −3/2, 5/3, −2/3, −15/26}` and all `k ≤ 13`, the columns of
  the direct solution equal `x^k F_{r,k}(x)/(x;x)^{3k}` through `x^23`. Perturbing `β_k` by
  `1/1000` makes every column `k ≥ 2` fail.
- Each unformalised ingredient is checked separately on q-series: Ramanujan's system, the
  intertwining of `QPoly.theta` with `q d/dq`, `J₀ = (q;q)³`, `J_m = c_m J₀` for `m ≤ 7`, and
  the bilateral expansion to order `(u^10, q^40)`.

This is strong evidence, and the derivation is classical, but it is not a machine-checked
proof. Public statements should keep the two apart: *the quasimodular hierarchy is formally
verified; its identification with Hanna's triangle is a classical argument, numerically
confirmed, and not formalised in this repository.*

---

## 5. Open items for the author

1. **Copyright headers (finding 14).** Decide on one attribution and apply it to all Lean
   files. The files added in this audit carry the header used by `Challenge.lean`.
2. **External links.** Confirm that the two `related_formalizations` URLs resolve and that
   their descriptions are accurate, in particular the statement that this work "builds on" the
   `math0` file and is "independent" of `lflowers01/oeis-a355350`.
3. **Novelty.** The ingredients are classical: Lagrange inversion producing Fuss–Catalan
   numbers, and the quasimodularity of the Taylor coefficients of Jacobi's theta function
   (Kaneko–Zagier). `sources[0].note` calls this the "first formalised presentation", which is
   a claim about formalisation and is plausible. Whether the threshold law, the Master Formula
   and the `k = 13` coefficients are new as *mathematics* was not investigated. A literature
   check is advisable before the announcement asserts it.
4. **Wording of the announcement.** Use the sentence at the end of section 4, or formalise the
   bridge. According to the README, `lflowers01/oeis-a355350` formalises Jacobi's identity over
   Mathlib, so a joint statement may be within reach.
5. **Where the five supplementary theorems live.** They are outside the comparator challenge
   only to keep `Challenge.lean` under 300 lines. If you would rather have all seventeen in
   the challenge and accept the review-surface warning, move the five statements from
   `Supplement.lean` into `Challenge.lean` and `Solution.lean` and add their names to
   `comparator.json`; commit `18e9a78` is exactly that state and passed the pipeline.
6. **Human review.** `review.status` remains `self-assessed`.

---

## 6. Changes made by this audit

`Challenge.lean`, `Solution.lean` and `comparator.json` are unchanged.

New supplementary theorems, stated and exported in `Supplement.lean` and proved in
`AllRFussCatalan/Sharpness.lean`:

| Theorem | Name | Content |
|---|---|---|
| 3e | `sigma1_coefficient_all_columns` | Universal Σ₁-coefficient law. |
| 3f | `quasimodular_seed_spectral_gap` | The seed has spectral gap exactly 3; threshold law at `k = 6`. |
| 3g | `fussCatalan_eq_zero_iff` | The Fuss–Catalan roots of 3d are all the roots. |
| 4c | `weight12_decompositions_unique` | Both weight-12 decompositions are direct. |
| 4d | `k13_delta_onset_sharp` | The Δ onset at `k = 13` is sharp and its coefficients are forced. |

New tooling:

- `scripts/check.sh`: one command for every machine check.
- `scripts/CheckStatements.lean`: exact statement-equivalence check, audit of the
  supplementary statements, and axiom audit.
- `.github/workflows/ci.yml`: runs `scripts/check.sh` on pushes and pull requests.
- `verification/`: independent exact-arithmetic verification, including the OEIS data.

Edits to existing files:

- `README.md`: bridge statement and derivation, table of the twelve challenge and five
  supplementary theorems, corrected wording (findings 2–4, 8, 9), reproduction instructions.
- `formalization.yaml`: new results, corrected wording, review notes.
- `AllRFussCatalan.lean`, `lakefile.toml`: complete root module and the `Supplement`
  library, both built by default.
- `AllRFussCatalan/FPS.lean`, `ColumnsK1ToK8.lean`, `QuasimodularRing.lean`: comments only.

---

## 7. Reproducing this audit

```bash
scripts/check.sh            # everything; needs elan and python3
scripts/check.sh --quick    # without the kernel replay
python3 verification/verify.py
```
