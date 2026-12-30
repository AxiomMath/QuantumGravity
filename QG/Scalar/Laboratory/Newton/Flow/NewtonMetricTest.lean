import QG.Scalar.Geometry.Dirichlet.ActionSlope
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation

/-! Uniform pointwise metric control by the dilated free phase. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (dilatedEnergy dilatedEnergy_position
  pointwiseFields_xNorm_two xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (freeMetric scalarValue positionInput_apply)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private freeMetric_coordinates from QG.Scalar.Geometry.Dirichlet.ActionSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Each free metric component is bounded pointwise by the phase at every positive scale. -/
theorem newton_metric_test (c : Constants) (l : Axis × Axis) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v)
      (x : Space3),
      |scalarValue x (freeMetric c l (coordinates 2 v))| ≤
        C * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨K, hK, hFields⟩ := pointwiseFields_xNorm_two
  let A := 1 + |c.kappa|
  have hA : 0 < A := by dsimp [A]; positivity
  let N := Real.sqrt (Fintype.card Component)
  have hN : 0 < N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨sc⟩))
  refine ⟨A * K * N, mul_pos (mul_pos hA hK) hN, ?_⟩
  intro s hs v hv x
  let z := dilatedEnergy s v
  let i := tt l.1 l.2
  have hz : SmoothEnergy z := fun m => (dilatedEnergy_X_of_pos hs (hv m)).1
  have hread : scalarValue x (freeMetric c l (coordinates 2 v)) = c.kappa * position v i x := by
    rw [freeMetric_coordinates c l (hv 2), map_smul, smul_eq_mul]
    exact congrArg (c.kappa * ·) (positionInput_apply hv i x)
  have hpos : position z i (s • x) = position v i x := by
    rw [dilatedEnergy_position hs, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hField : ‖position z i (s • x)‖ ≤ K * xNorm 2 z := by
    have hgrad : 0 ≤ ∑ j : Axis, ‖partialD (position z i) j (s • x)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hFields z hz i (s • x), norm_nonneg (velocity z i (s • x)), hgrad]
  rw [hread, ← hpos, abs_mul, ← Real.norm_eq_abs (position z i (s • x)), newtonPhaseDilation_apply]
  change |c.kappa| * ‖position z i (s • x)‖ ≤ A * K * N * ‖coordinates 2 z‖
  calc
    _ ≤ A * (K * xNorm 2 z) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hField (norm_nonneg _) hA.le
    _ ≤ A * (K * (N * ‖coordinates 2 z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (xNorm_le_coordinates (hz 2)) hK.le) hA.le
    _ = _ := by simp only [mul_assoc]

end QG.Scalar.Laboratory
