/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import AllRFussCatalan.Defs
import AllRFussCatalan.Sharpness

@[expose] public section

/-!
# Supplementary theorems

Five further theorems about the objects defined in `Challenge.lean`, proved without `sorry` and
with the same three standard axioms. They make precise what the twelve challenge theorems leave
implicit: that the root collapse of the `Σ₁`-coefficient is universal (3e), that the seed has
spectral gap exactly 3 (3f), that the Fuss–Catalan roots of Theorem 3d are all the roots (3g),
and that the `Δ` onset at `k = 13` is sharp with well-defined coefficients (4c, 4d).

They are kept out of `Challenge.lean` so that the comparator-audited specification stays a
single file of under 300 lines. This file publicly imports only `AllRFussCatalan.Defs`, the
token-for-token copy of the definitions of `Challenge.lean`; `scripts/CheckStatements.lean`
checks that every statement below, once elaborated, refers to nothing beyond the Lean core
library and those definitions, exactly as they are in `Challenge.lean`.
-/

namespace FussCatalanQuasimodular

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
