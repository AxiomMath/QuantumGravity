import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

/-! Orthogonal symmetry of the reflected Fourier kernels in the actual leading frame. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory ScalarModel Boson Fields QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
open scoped FourierTransform InnerProductSpace

set_option autoImplicit false

private theorem frame_inverse_cis (f : Space3 → ℂ) (x : Space3) :
    radialAngularInverse f x =
      (radialAngularFactor : ℂ) * ∫ k, cis ⟪k, x⟫_ℝ * f k := by
  have h : 0 < 2 * Real.pi := by positivity
  rw [radialAngularInverse, Real.fourierInv_eq']
  refine congrArg ((radialAngularFactor : ℂ) * ·) (integral_congr_ae (.of_forall fun k => ?_))
  change Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • f k =
    cis ⟪k,x⟫_ℝ * f k
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
  simp only [cis, smul_eq_mul, mul_comm Complex.I]

/-- The Fourier kernel is common to all the tensor entries. Its radiality follows
from the identified physical logarithm and L¹ uniqueness, even at low momentum. -/
theorem pilotGrazingFrameRadial (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {lam : Space3 → ℝ} (hLam : ∀ x, x ≠ 0 → lam (U x) = lam x)
    {d : Component → Space3 → ℂ} (hd : ∀ a, Measurable (d a) ∧ Integrable (d a))
    (hD : ∀ a z, radialAngularInverse (d a) z =
      ((flightFrameScale a * Real.log (lam z) : ℝ) : ℂ)) :
    ∀ a b, componentRotation U a b ≠ 0 → (fun k => d a (U k)) =ᵐ[volume] d b := by
  intro a b hab
  have hScale : flightFrameScale a = flightFrameScale b := by
    rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨p,q⟩ | b
    all_goals first | rfl | exact (hab rfl).elim
  apply cis_integral_injective
    ((U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).2 (hd a).2) (hd b).2
  intro x
  have hPhysical : radialAngularInverse (d a) (U x) = radialAngularInverse (d b) x := by
    have hx : lam (U x) = lam x := by
      by_cases h : x = 0
      · rw [h, map_zero]
      exact hLam x h
    rw [hD, hD, hScale, hx]
  rw [frame_inverse_cis, frame_inverse_cis] at hPhysical
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialAngularFactor
    positivity
  refine Eq.trans ?_ (mul_left_cancel₀ hFactor hPhysical)
  simpa only [Function.comp_apply, U.inner_map_map] using
    U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
      (fun k => cis ⟪k, U x⟫_ℝ * d a k)

end QG.Scalar.Measurements.Stations
