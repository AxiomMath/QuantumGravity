import QG.Scalar.Measurements.NullFaces.Operators.FaceClippedDuhamel

/-! Dated comparison of a column with a bounded autonomous drive. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Laboratory
open ScalarModel

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

open private faceClippedEvolution_reverseDeriv from QG.Scalar.Measurements.NullFaces.Operators.FaceClippedDuhamel

/-- A continuous column on a closed date interval stays within the
integrated differential residual of the unitary orbit of its first value. -/
theorem labDatedDuhamel {H : Hilbert} (B : Op H) (hB : IsSelfAdjoint B)
    {a b : ℝ} (hab : a ≤ b) {u ρ : ℝ → H.E}
    (hu : ContinuousOn u (Icc a b)) (hρ : ContinuousOn ρ (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt u (Complex.I • B (u s) + ρ s) s) :
    ‖u b - faceClippedUnitary B hB (b-a) (u a)‖ ≤ ∫ s in a..b, ‖ρ s‖ := by
  let F (s : ℝ) := faceClippedEvolution B (b-s) (u s)
  let R (s : ℝ) := faceClippedEvolution B (b-s) (ρ s)
  have hc : Continuous (fun s : ℝ => faceClippedEvolution B (b-s)) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hF : ContinuousOn F (Icc a b) := hc.continuousOn.clm_apply hu
  have hR : ContinuousOn R (Icc a b) := hc.continuousOn.clm_apply hρ
  have hderiv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt F (R s) s := by
    have h := (faceClippedEvolution_reverseDeriv B b s).clm_apply (hd s hs)
    change HasDerivAt F
      (-(faceClippedEvolution B (b-s) (Complex.I • B (u s))) +
        faceClippedEvolution B (b-s) (Complex.I • B (u s) + ρ s)) s at h
    simpa only [map_add, neg_add_cancel_left, R] using h
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hderiv
    ((uIcc_of_le hab).symm ▸ hR).intervalIntegrable
  have hEnd : F b = u b := by simp [F, faceClippedEvolution]
  have hStart : F a = faceClippedUnitary B hB (b-a) (u a) := rfl
  rw [← hEnd, ← hStart, ← hInt]
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := R) hab
  simpa only [R, ← faceClippedUnitary_apply B hB, LinearIsometryEquiv.norm_map] using h

end QG.Scalar.Laboratory
