/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import AllRFussCatalan.Defs
import AllRFussCatalan.Sharpness

@[expose] public section

/-!
# Solution: All-r Fuss-Catalan Quasimodular Master Formula and k = 13 Ramanujan Delta Onset

Imports the proof-free public definitions in `AllRFussCatalan.Defs` together with the
internal proof and bridge modules (`AllRFussCatalan.Bridge`, `AllRFussCatalan.Sharpness`) to
discharge every target theorem declared in `Challenge.lean` without `sorry` or external
dependencies. `scripts/CheckStatements.lean` checks that the statements below are the same
terms as those of `Challenge.lean`.
-/

namespace FussCatalanQuasimodular

/-- **Theorem 1a:** Existence, uniqueness, and additive flow group law for Lagrange flows. -/
theorem lagrangeFlow_exists_unique_and_group {R : Type} [CommQAlgOps R] [IsCommQAlg R]
    (r s : Rat) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlgOps.one) :
    (∃ F : FPS R, IsLagrangeFlow r Φ F ∧ ∀ G : FPS R, IsLagrangeFlow r Φ G → FPS.Eqv G F) ∧
    (∀ Fs Frs : FPS R, IsLagrangeFlow s Φ Fs → IsLagrangeFlow (r + s) Φ Frs → IsLagrangeFlow r Fs Frs) :=
  FussCatalanBridge.lagrangeFlow_exists_unique_and_group_proof r s Φ hΦ0

/-- **Theorem 1b (Spectral-Gap Threshold Law):** Zero-defect (`k < g`), linear (`g ≤ k < 2g`),
    and sharp quadratic Burgers onset (`k = 2g`) windows. -/
theorem lagrangeFlow_spectral_gap_threshold {R : Type} [CommQAlgOps R] [IsCommQAlg R]
    (r : Rat) (g : Nat) (hg : 1 ≤ g) (E F : FPS R) (hE : FPS.VanishesBelow g E)
    (hF : IsLagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) F) :
    (∀ m : Nat, m + 1 < g → F (m + 1) = CommQAlgOps.smul (fussCatalan r (m + 1)) CommQAlgOps.one) ∧
    (∀ m : Nat, g ≤ m + 1 → m + 1 < 2 * g →
      F (m + 1) = CommQAlgOps.add (CommQAlgOps.smul (fussCatalan r (m + 1)) CommQAlgOps.one)
        (FPS.mul (FPS.oneSubInvPow (r * ((m + 1 : Nat) : Rat))) E (m + 1))) ∧
    (F (2 * g) = CommQAlgOps.add (CommQAlgOps.add
        (CommQAlgOps.smul (fussCatalan r (2 * g)) CommQAlgOps.one)
        (FPS.mul (FPS.oneSubInvPow (r * ((2 * g : Nat) : Rat))) E (2 * g)))
      (CommQAlgOps.smul ((g : Rat) * r) (CommQAlgOps.mul (E g) (E g)))) :=
  FussCatalanBridge.lagrangeFlow_spectral_gap_threshold_proof r g hg E F hE hF

/-- **Theorem 2a:** `QPoly` is a commutative `ℚ`-algebra and `QPoly.theta` is a `ℚ`-derivation
    satisfying Ramanujan's differential system on `(E₂, E₄, E₆)`. -/
theorem qpoly_commQAlg_and_ramanujan_derivation :
    IsCommQAlg QPoly ∧
    (∀ p q : QPoly, QPoly.theta (QPoly.add p q) = QPoly.add (QPoly.theta p) (QPoly.theta q)) ∧
    (∀ c : Rat, ∀ p : QPoly, QPoly.theta (QPoly.smul c p) = QPoly.smul c (QPoly.theta p)) ∧
    (∀ p q : QPoly, QPoly.theta (QPoly.mul p q) = QPoly.add (QPoly.mul (QPoly.theta p) q) (QPoly.mul p (QPoly.theta q))) ∧
    (QPoly.theta QPoly.E2 = QPoly.smul ((1 : Rat) / 12) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E2) QPoly.E4)) ∧
    (QPoly.theta QPoly.E4 = QPoly.smul ((1 : Rat) / 3) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E4) QPoly.E6)) ∧
    (QPoly.theta QPoly.E6 = QPoly.smul ((1 : Rat) / 2) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E6) (QPoly.mul QPoly.E4 QPoly.E4))) :=
  FussCatalanBridge.qpoly_commQAlg_and_ramanujan_derivation_proof

/-- **Theorem 2b (Abstract Covariant Ladder):** `J_{m+1} = 8 θ J_m + J_m` from
    `8 θ J₀ = (E₂ - 1) J₀` factors universally as `J_m = c_m · J₀`. -/
theorem covariant_ladder_from_diff_alg {R : Type} [CommQAlgOps R] [IsCommQAlg R]
    (θ : R → R)
    (hθ_add : ∀ a b, θ (CommQAlgOps.add a b) = CommQAlgOps.add (θ a) (θ b))
    (hθ_smul : ∀ q a, θ (CommQAlgOps.smul q a) = CommQAlgOps.smul q (θ a))
    (hθ_mul : ∀ a b, θ (CommQAlgOps.mul a b) = CommQAlgOps.add (CommQAlgOps.mul (θ a) b) (CommQAlgOps.mul a (θ b)))
    (E2 : R) (J : Nat → R)
    (hJ0 : CommQAlgOps.smul 8 (θ (J 0)) = CommQAlgOps.mul (CommQAlgOps.sub E2 CommQAlgOps.one) (J 0))
    (hJstep : ∀ m, J (m + 1) = CommQAlgOps.add (CommQAlgOps.smul 8 (θ (J m))) (J m)) :
    let c : Nat → R := Nat.rec CommQAlgOps.one (fun _ prev =>
      CommQAlgOps.add (CommQAlgOps.smul 8 (θ prev)) (CommQAlgOps.mul E2 prev))
    ∀ m : Nat, J m = CommQAlgOps.mul (c m) (J 0) :=
  FussCatalanBridge.covariant_ladder_from_diff_alg_proof θ hθ_add hθ_smul hθ_mul E2 J hJ0 hJstep

/-- **Theorem 2c (Universal All-`k`, All-`r` Master Formula):** Unique `Φ` satisfying `IsPhiQM Φ`
    with `masterFormula r` as its exact Lagrange flow for every `r ∈ ℚ`. -/
theorem masterFormula_eq_lagrangeFlow :
    (∃ Φ : FPS QPoly, IsPhiQM Φ ∧ ∀ Ψ : FPS QPoly, IsPhiQM Ψ → FPS.Eqv Ψ Φ) ∧
    (∀ Φ : FPS QPoly, IsPhiQM Φ → ∀ r : Rat, IsLagrangeFlow r Φ (masterFormula r)) :=
  FussCatalanBridge.masterFormula_eq_lagrangeFlow_proof

/-- **Theorem 2d (Weight Grading and Critical-Line Parity Dichotomy):** Weight bound, weight-`2j`
    slice formula, even-column vanishing at `r = -1/2 - 1/k`, and odd pure-top homogeneity. -/
theorem masterFormula_weight_grading_and_critical_parity (r : Rat) :
    (∀ m : Nat, QPoly.isWeightLe (2 * (m / 2)) (masterFormula r (m + 1))) ∧
    (∀ m j : Nat, j ≤ m / 2 →
      QPoly.weightProj (2 * j) (masterFormula r (m + 1)) =
        QPoly.smul (betaK r (m + 1) ^ (m - 2 * j) / (((m + 1) * fact (m - 2 * j) : Nat) : Rat)) (psiCoeff (m + 1) j)) ∧
    (∀ m : Nat, let k := 2 * (m + 1); masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k = QPoly.zero) ∧
    (∀ m : Nat, let k := 2 * m + 1
      masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k = QPoly.smul ((k : Rat)⁻¹) (psiCoeff k m) ∧
      QPoly.isHomog (2 * m) (masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k)) :=
  FussCatalanBridge.masterFormula_weight_grading_and_critical_parity_proof r

/-- **Theorem 3a (Exact All-`r` Columns 1–5):** Universal divisor-sum closed forms for all `r ∈ ℚ`. -/
theorem columns_1_to_5_all_r (r : Rat) :
    masterFormula r 1 = QPoly.one ∧
    masterFormula r 2 = QPoly.smul (fussCatalan r 2) QPoly.one ∧
    masterFormula r 3 = QPoly.add (QPoly.smul (fussCatalan r 3) QPoly.one) Sigma1 ∧
    masterFormula r 4 = QPoly.add (QPoly.smul (fussCatalan r 4) QPoly.one) (QPoly.smul (betaK r 4) Sigma1) ∧
    masterFormula r 5 = QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 5) QPoly.one) (QPoly.smul (((1 : Rat) / 2) * betaK r 5 ^ 2) Sigma1))
      (QPoly.smul (-(5 : Rat) / 4) tSigma1)) (QPoly.smul ((9 : Rat) / 8) Sigma3) :=
  FussCatalanBridge.columns_1_to_5_all_r_proof r

/-- **Theorem 3b (Exact All-`r` Columns 6–8):** Universal divisor-sum closed forms for all `r ∈ ℚ`. -/
theorem columns_6_to_8_all_r (r : Rat) :
    masterFormula r 6 = QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 6) QPoly.one) (QPoly.smul (((1 : Rat) / 6) * betaK r 6 ^ 3) Sigma1))
      (QPoly.smul ((-(3 : Rat) / 2) * betaK r 6) tSigma1)) (QPoly.smul (((4 : Rat) / 3) * betaK r 6) Sigma3) ∧
    masterFormula r 7 = QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 7) QPoly.one) (QPoly.smul (((1 : Rat) / 24) * betaK r 7 ^ 4) Sigma1))
      (QPoly.smul ((-(7 : Rat) / 8) * betaK r 7 ^ 2) tSigma1)) (QPoly.smul (((37 : Rat) / 48) * betaK r 7 ^ 2) Sigma3))
      (QPoly.smul ((49 : Rat) / 48) t2Sigma1)) (QPoly.smul (-(259 : Rat) / 192) tSigma3)) (QPoly.smul ((45 : Rat) / 128) Sigma5) ∧
    masterFormula r 8 = QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 8) QPoly.one) (QPoly.smul (((1 : Rat) / 120) * betaK r 8 ^ 5) Sigma1))
      (QPoly.smul ((-(1 : Rat) / 3) * betaK r 8 ^ 3) tSigma1)) (QPoly.smul (((7 : Rat) / 24) * betaK r 8 ^ 3) Sigma3))
      (QPoly.smul (((4 : Rat) / 3) * betaK r 8) t2Sigma1)) (QPoly.smul ((-(7 : Rat) / 4) * betaK r 8) tSigma3))
      (QPoly.smul (((9 : Rat) / 20) * betaK r 8) Sigma5) :=
  FussCatalanBridge.columns_6_to_8_all_r_proof r

/-- **Theorem 3c (`k = 6` Burgers Cube Completion):** Ramanujan's quadratic closure for `Σ₁²`
    and exact cancellation completing the `k = 6` linear defect plus `+3 r Σ₁²` into `(1/6) β₆³ Σ₁`. -/
theorem k6_burgers_cube_completion (r : Rat) (Φ : FPS QPoly) (hΦ : IsPhiQM Φ) :
    QPoly.mul Sigma1 Sigma1 =
      QPoly.add (QPoly.add (QPoly.smul ((1 : Rat) / 12) Sigma1) (QPoly.smul (-(1 : Rat) / 2) tSigma1))
        (QPoly.smul ((5 : Rat) / 12) Sigma3) ∧
    QPoly.add (FPS.mul (FPS.oneSubInvPow (r * 6)) (FPS.sub Φ (FPS.oneSubInvPow 1)) 6)
      (QPoly.smul (3 * r) (QPoly.mul Sigma1 Sigma1)) =
    QPoly.add (QPoly.add (QPoly.smul (((1 : Rat) / 6) * betaK r 6 ^ 3) Sigma1)
      (QPoly.smul ((-(3 : Rat) / 2) * betaK r 6) tSigma1)) (QPoly.smul (((4 : Rat) / 3) * betaK r 6) Sigma3) :=
  FussCatalanBridge.k6_burgers_cube_completion_proof r Φ hΦ

/-- **Theorem 3d (Root-Collapse Dichotomy):** Double/triple `Σ₁`-roots at `k = 5, 6`
    contrasted with the `k - 1` simple rational roots of `fussCatalan r k`. -/
theorem root_collapse_dichotomy_vs_fussCatalan (r : Rat) :
    (((1 : Rat) / 2) * betaK r 5 ^ 2 = ((1 : Rat) / 8) * (10 * r + 7) ^ 2) ∧
    (((1 : Rat) / 6) * betaK r 6 ^ 3 = ((4 : Rat) / 3) * (3 * r + 2) ^ 3) ∧
    (∀ k s : Nat, 0 < k → s < k - 1 → fussCatalan ((s : Rat) / (k : Rat) - 1) k = 0) :=
  FussCatalanBridge.root_collapse_dichotomy_vs_fussCatalan_proof r

/-- **Theorem 3e (Universal `Σ₁`-Coefficient Law):** `Ψ_{k,1} = -(k/24) E₂` for every `k`, and for
    every column `k = m + 3 ≥ 3` the weight-2 slice of `F_{r,k}` is `β_k(r)^{k-3}/(k-3)!` times that
    of `Σ₁`: the root collapse of Theorem 3d is universal, of exact multiplicity `k - 3`. -/
theorem sigma1_coefficient_all_columns (r : Rat) :
    (∀ k : Nat, psiCoeff k 1 = QPoly.smul (-(k : Rat) / 24) QPoly.E2) ∧
    (∀ m : Nat, QPoly.weightProj 2 (masterFormula r (m + 3)) =
      QPoly.smul (betaK r (m + 3) ^ m / ((fact m : Nat) : Rat)) (QPoly.weightProj 2 Sigma1)) :=
  FussCatalanBridge.sigma1_coefficient_all_columns_proof r

/-- **Theorem 3f (Spectral Gap `g = 3` of the Quasimodular Seed):** `Φ = (1 - u)⁻¹ + E` with
    `E₀ = E₁ = E₂ = 0` and `E₃ = Σ₁ ≠ 0`, so Theorem 1b applies with `g = 3` and its quadratic
    onset at `k = 6` reads `F_{r,6} = C₆(r) + [u⁶]((1 - u)^{-6r} E) + 3 r Σ₁²`. -/
theorem quasimodular_seed_spectral_gap (r : Rat) (Φ : FPS QPoly) (hΦ : IsPhiQM Φ) :
    FPS.VanishesBelow 3 (FPS.sub Φ (FPS.oneSubInvPow 1)) ∧
    FPS.sub Φ (FPS.oneSubInvPow 1) 3 = Sigma1 ∧
    Sigma1 ≠ QPoly.zero ∧
    masterFormula r 6 = QPoly.add (QPoly.add (QPoly.smul (fussCatalan r 6) QPoly.one)
        (FPS.mul (FPS.oneSubInvPow (r * 6)) (FPS.sub Φ (FPS.oneSubInvPow 1)) 6))
      (QPoly.smul (3 * r) (QPoly.mul Sigma1 Sigma1)) :=
  FussCatalanBridge.quasimodular_seed_spectral_gap_proof r Φ hΦ

/-- **Theorem 3g (The Fuss–Catalan Roots of Theorem 3d Are All the Roots):** for `k ≥ 1`,
    `C_k(r) = 0` exactly when `r = s/k - 1` for some `0 ≤ s < k - 1`. These `k - 1` values are
    distinct and `C_k` has degree `k - 1` in `r`, so all its roots are simple, in contrast with
    the single root of multiplicity `k - 3` of the `Σ₁`-coefficient (Theorem 3e). -/
theorem fussCatalan_eq_zero_iff (r : Rat) (k : Nat) (hk : 0 < k) :
    fussCatalan r k = 0 ↔ ∃ s : Nat, s < k - 1 ∧ r = (s : Rat) / (k : Rat) - 1 :=
  FussCatalanBridge.fussCatalan_eq_zero_iff_proof r k hk

/-- **Theorem 4a (Sharp `k = 13` Ramanujan `Δ` Onset, Decomposition 1):**
    In `M̃₁₂ = ℚ E₁₂ ⊕ ℚ Δ ⊕ θ(M̃₁₀)`, `Δ`-coefficient is `-109967 / 150450048000` for all `r ∈ ℚ`. -/
theorem k13_ramanujan_delta_decomp1 (r : Rat) :
    ∃ P : QPoly, QPoly.isHomog 10 P ∧
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul ((231 : Rat) / 54525952) E12)
          (QPoly.smul (-(109967 : Rat) / 150450048000) Delta)) (QPoly.theta P) :=
  FussCatalanBridge.k13_ramanujan_delta_decomp1_proof r

/-- **Theorem 4b (Sharp `k = 13` Ramanujan `Δ` Onset, Decomposition 2):**
    In `M̃₁₂ = ℚ E₁₂ ⊕ ℚ Δ ⊕ E₂ M̃₁₀`, `Δ`-coefficient is `+32539 / 40120012800` for all `r ∈ ℚ`. -/
theorem k13_ramanujan_delta_decomp2 (r : Rat) :
    ∃ Q : QPoly, QPoly.isHomog 10 Q ∧
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul ((162443 : Rat) / 86082335539200) E12)
          (QPoly.smul ((32539 : Rat) / 40120012800) Delta)) (QPoly.mul QPoly.E2 Q) :=
  FussCatalanBridge.k13_ramanujan_delta_decomp2_proof r

/-- **Theorem 4c (Both Weight-12 Decompositions Are Direct):** in `ℚ E₁₂ ⊕ ℚ Δ ⊕ θ(M̃₁₀)` and in
    `ℚ E₁₂ ⊕ ℚ Δ ⊕ E₂ M̃₁₀` the `E₁₂`-coefficient, the `Δ`-coefficient and the weight-10 part are
    uniquely determined, so "the `Δ`-coefficient" of Theorems 4a/4b is a well-defined invariant. -/
theorem weight12_decompositions_unique (a b a' b' : Rat) (P P' : QPoly)
    (hP : QPoly.isHomog 10 P) (hP' : QPoly.isHomog 10 P') :
    (QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.theta P) =
      QPoly.add (QPoly.add (QPoly.smul a' E12) (QPoly.smul b' Delta)) (QPoly.theta P') →
        a = a' ∧ b = b' ∧ P = P') ∧
    (QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.mul QPoly.E2 P) =
      QPoly.add (QPoly.add (QPoly.smul a' E12) (QPoly.smul b' Delta)) (QPoly.mul QPoly.E2 P') →
        a = a' ∧ b = b' ∧ P = P') :=
  FussCatalanBridge.weight12_decompositions_unique_proof a b a' b' P P' hP hP'

/-- **Theorem 4d (The `Δ` Onset at `k = 13` Is Sharp):** columns `k ≤ 12` have weight `≤ 10`
    (no room for `Δ`); the weight-12 slice of column 13 is `(1/13) Ψ_{13,6}`, the same for every
    `r`; and every decomposition of it has exactly the coefficients of Theorems 4a/4b. -/
theorem k13_delta_onset_sharp (r : Rat) :
    (∀ k : Nat, k ≤ 12 → QPoly.isWeightLe 10 (masterFormula r k)) ∧
    QPoly.weightProj 12 (masterFormula r 13) = QPoly.smul ((13 : Rat)⁻¹) (psiCoeff 13 6) ∧
    (∀ a b : Rat, ∀ P : QPoly, QPoly.isHomog 10 P →
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.theta P) →
      a = (231 : Rat) / 54525952 ∧ b = -(109967 : Rat) / 150450048000) ∧
    (∀ a b : Rat, ∀ Q : QPoly, QPoly.isHomog 10 Q →
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul a E12) (QPoly.smul b Delta)) (QPoly.mul QPoly.E2 Q) →
      a = (162443 : Rat) / 86082335539200 ∧ b = (32539 : Rat) / 40120012800) :=
  FussCatalanBridge.k13_delta_onset_sharp_proof r

end FussCatalanQuasimodular

end
