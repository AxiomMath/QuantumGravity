import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy

/-! Orthogonal covariance of the canonical flow on its signed solution window. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open private rotate_ae rotate_ball rotate_x rotate_xNorm rotate_L2Limit
  rotate_weight rotate_smul rotate_sub rotate_vectorField from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

theorem stationSpherical_flow {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {y z : Amp} {d t : ℝ} (hd : d ∈ Ioc 0 e.small)
    (hy : SmoothEnergy y) (hz : SmoothEnergy z) (hs : xNorm 6 y ≤ d)
    (h : z =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U y) (ht : |t| ≤ e.time/d) :
    e.flow z t =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (e.flow y t) := by
  have hFlow := (e.evolution y d hy hs hd).1
  have hRotated :
      solves e.radius e.grad z (fun s => QG.Scalar.Laboratory.facePastRotateAmp U (e.flow y s)) (e.time / d) := by
    refine ⟨(rotate_ae U hFlow.1).trans h.symm, ?_⟩
    intro s hsigned
    obtain ⟨hb, hw, hlim⟩ := hFlow.2 s hsigned
    refine ⟨rotate_ball U hb, fun m => rotate_x U (hw m), fun m => ?_⟩
    have hLimit := rotate_L2Limit U (hlim m)
    simp only [rotate_weight, rotate_smul, rotate_sub, rotate_vectorField] at hLimit
    refine Fields.ScalarParity.l2Limit_congr hLimit
      (Eventually.of_forall fun _ => EventuallyEq.rfl) ?_
    filter_upwards [QG.Scalar.Laboratory.facePast_gradient_rotate e U hb] with k hk
    exact congrArg (fun v : Fibre => bracket k ^ m • ((-Complex.I * (‖k‖ : ℂ)) • v)) hk.symm
  have hSize : xNorm 6 z ≤ d := by
    rw [xNorm_congr h, rotate_xNorm]
    exact hs
  exact ((e.evolution z d hz hSize hd).2.1 _ hRotated t ht).symm

end QG.Scalar.Measurements.Stations
