import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.PiLp

/-! A finite square-sum estimate for commutator columns under strong unitary evolution. -/

noncomputable section

open QG.ScalarModel QG.Boson
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A uniform square-sum bound on the generator commutators controls the
evolved commutator columns with a factor equal to the interval length. -/
theorem stationCountDuhamel {H : Hilbert} {ι : Type} [Fintype ι]
    (A : ι → Op H) (U : ℝ → Unitary H H) (G : ℝ → Op H)
    {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hStart : ∀ v, U a v = v)
    (hU : ∀ s ∈ Set.Icc a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s)
    (hG : ∀ s ∈ Set.Icc a b, ∀ v,
      (∑ i, ‖A i (G s v) - G s (A i v)‖^2) ≤ (C*‖v‖)^2) (v : H.E) :
    (∑ i, ‖A i (U b v) - U b (A i v)‖^2) ≤ ((b-a)*C*‖v‖)^2 := by
  let p (s : ℝ) (i : ι) := (U s).symm (A i (U s v))
  let dp (s : ℝ) (i : ι) := (U s).symm (A i (G s (U s v)) - G s (A i (U s v)))
  let columns (s : ℝ) := WithLp.toLp 2 (p s)
  let dColumns (s : ℝ) := WithLp.toLp 2 (dp s)
  have hColumnDeriv (s : ℝ) (hs : s ∈ Set.Icc a b) (i : ι) :
      HasDerivAt (fun r => p r i) (dp s i) s := by
    have hA : HasDerivAt (fun r => A i (U r v)) (A i (G s (U s v))) s :=
      ((A i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hU s hs v)
    apply Fields.inverse_unitary_column_deriv (fun w => (hU s hs w).continuousAt) _ hA
    simpa only [p, LinearIsometryEquiv.apply_symm_apply] using hU s hs (p s i)
  have hDeriv (s : ℝ) (hs : s ∈ Set.Icc a b) : HasDerivAt columns (dColumns s) s := by
    have hp : HasDerivAt p (dp s) s := hasDerivAt_pi.mpr (hColumnDeriv s hs)
    let toL2 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H.E)).symm.toContinuousLinearMap
    exact toL2.hasFDerivAt.comp_hasDerivAt s hp
  have hBound (s : ℝ) (hs : s ∈ Set.Icc a b) : ‖dColumns s‖ ≤ C * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [dColumns, dp, PiLp.toLp_apply, LinearIsometryEquiv.norm_map] using hG s hs (U s v)
  have hDistance : ‖columns b - columns a‖ ≤ (C * ‖v‖) * (b - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hDeriv s hs).hasDerivWithinAt)
      (fun s hs => hBound s (Set.Ico_subset_Icc_self hs)) b ⟨hab, le_rfl⟩
  have hInitial (w : H.E) : (U a).symm w = w := by
    simpa only [hStart w] using (U a).symm_apply_apply w
  have hSquare : ‖columns b - columns a‖^2 = ∑ i, ‖A i (U b v) - U b (A i v)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [columns, PiLp.sub_apply, p, hStart v, hInitial]
    have hPull : (U b).symm (A i (U b v) - U b (A i v)) =
        (U b).symm (A i (U b v)) - A i v := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [← hPull, LinearIsometryEquiv.norm_map]
  rw [← hSquare, show (b-a)*C*‖v‖ = (C * ‖v‖) * (b - a) by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC (norm_nonneg _))
    (sub_nonneg.mpr hab))).mpr hDistance

end QG.Scalar.Measurements.Stations
