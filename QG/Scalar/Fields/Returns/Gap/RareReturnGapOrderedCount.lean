import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorWeight
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-! The local translated-mode insertion on the vacuum and one-particle
intermediate spaces of the ordered Wick columns. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapThreshold_lower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

variable {H : Hilbert}

local instance orderedModes_finite (mode : Fin 3 → H.E) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range mode)) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range mode)

/-- The orthogonal projection models the translated-mode number on the
vacuum and one-particle intermediate spaces. In that application all
three modes lie in the one-particle space. -/
def rareReturn_orderedModeNumber (mode : Fin 3 → H.E) : Op H :=
  (Submodule.span ℂ (Set.range mode)).starProjection

theorem rareReturn_orderedModeNumber_idempotent (mode : Fin 3 → H.E) :
    IsIdempotentElem (rareReturn_orderedModeNumber mode) := by
  unfold rareReturn_orderedModeNumber
  let M := Submodule.span ℂ (Set.range mode)
  change M.starProjection * M.starProjection = M.starProjection
  ext x : 1
  exact M.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)

/-- The profile evaluated on the projection model for the intermediate occupation spectrum.
-/
theorem rareReturn_orderedModeCut_one (mode : Fin 3 → H.E) (F : ℝ → ℝ)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u = 1) {m : ℝ} (hm : 1 ≤ m) :
    cfc (fun n : ℝ => F (n / m)) (rareReturn_orderedModeNumber mode) = 1 := by
  let P := rareReturn_orderedModeNumber mode
  calc
    cfc (fun n : ℝ => F (n / m)) P = cfc (fun _ : ℝ => 1) P := by
      apply cfc_congr
      intro n hn
      have hs := (rareReturn_orderedModeNumber_idempotent mode).spectrum_subset ℝ hn
      rcases Set.mem_insert_iff.mp hs with rfl | h
      · exact hF _ (by simp)
      · obtain rfl := Set.mem_singleton_iff.mp h
        have hm₀ : 0 < m := zero_lt_one.trans_le hm
        exact hF _ ⟨by positivity, (div_le_iff₀ hm₀).mpr (by simpa only [one_mul] using hm)⟩
    _ = 1 := cfc_const_one (R := ℝ) (a := P) (isSelfAdjoint_starProjection _)

/-- On a selected stage, the cutoff parameter \(\lfloor r^2 j^{-1/8}\rfloor\) is large
enough for the projection model. -/
theorem rareReturn_orderedModeCut_shell (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1)) (n : ℕ)
    (hStage : 3 ≤ D.stage (cutDyad D.first n))
    (hT : T (D.stage (cutDyad D.first n)) ≤ cutDyad D.first n)
    (mode : Fin 3 → H.E) (F : ℝ → ℝ) (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u = 1) :
    let r := cutDyad D.first n
    let j := D.stage r
    let m := ⌊r^2 * (j : ℝ)^(-1/8 : ℝ)⌋₊
    cfc (fun x : ℝ => F (x / (m : ℝ))) (rareReturn_orderedModeNumber mode) = 1 := by
  intro r j m
  let k := j - 3
  have hk : k+3 = j := Nat.sub_add_cancel hStage
  have hPow : (2 : ℝ)^(k+1) ≤ r := (gapThreshold_lower T h₃ hGrow k).trans (hk ▸ hT)
  have hTwo : (2 : ℝ) ≤ 2^(k+1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k+1)
  have hr : 2 ≤ r := hTwo.trans hPow
  have hj : (j : ℝ) ≤ (2 : ℝ)^(k+2) := by
    have hp : j ≤ 2^(k+2) := by have := (k+2).lt_two_pow_self; omega
    exact_mod_cast hp
  have hjr : (j : ℝ) ≤ r^2 := by
    apply hj.trans
    rw [show k+2 = (k+1)+1 by omega, pow_succ]
    nlinarith only [hPow, hr, mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ r-2)]
  have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hj₀ : 0 ≤ (j : ℝ) := by positivity
  have hm : 1 ≤ m := by
    apply (Nat.one_le_floor_iff _).2
    rw [neg_div, Real.rpow_neg hj₀, ← div_eq_mul_inv, le_div_iff₀ (by positivity :
      0 < (j : ℝ)^(1/8 : ℝ)), one_mul]
    exact (Real.rpow_le_self_of_one_le hj₁ (by norm_num : (1/8 : ℝ) ≤ 1)).trans hjr
  exact rareReturn_orderedModeCut_one mode F hF (by exact_mod_cast hm)

/-- In the projection model, the cutoff factor leaves the raising row
and its Hilbert adjoint unchanged. In the Fock application, a raising
row reaches the intermediate space after one annihilation and its
adjoint after two annihilations. -/
theorem rareReturn_orderedModeCut_wick (mode : Fin 3 → H.E) (F : ℝ → ℝ)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u = 1) {m : ℝ} (hm : 1 ≤ m)
    (createPair removeOne : Op H) :
    let T := createPair.comp ((cfc (fun n : ℝ => F (n / m))
      (rareReturn_orderedModeNumber mode)).comp removeOne)
    T = createPair.comp removeOne ∧ T.adjoint = (createPair.comp removeOne).adjoint := by
  dsimp only
  rw [rareReturn_orderedModeCut_one mode F hF hm]
  have h : (1 : Op H).comp removeOne = removeOne := by
    ext u : 1
    rfl
  rw [h]
  exact ⟨rfl, rfl⟩

end QG.Scalar.Fields
