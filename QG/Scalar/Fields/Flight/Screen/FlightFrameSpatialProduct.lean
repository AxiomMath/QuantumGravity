import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

def flightFrameSpatialProduct (c : ℂ) (d u : Space3 → ℂ) (k : Space3) : ℂ :=
  c * u k + radialAngularProductSpectrum d u k

open scoped FourierTransform InnerProductSpace
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

private theorem flight_frame_spatial_inverse_cis (g : Space3 → ℂ) (x : Space3) :
    radialAngularInverse g x = (radialAngularFactor : ℂ) * ∫ k, cis ⟪k,x⟫_ℝ * g k := by
  have hScale : 0 < 2 * Real.pi := by positivity
  rw [radialAngularInverse, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  change Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • g k =
    cis ⟪k,x⟫_ℝ * g k
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hScale.ne', one_mul]
  simp only [cis, smul_eq_mul, mul_comm Complex.I]

theorem flight_frame_spatial_product (c : ℂ) {d u : Space3 → ℂ}
    (hd : Integrable d) (hu : Integrable u) :
    Integrable (flightFrameSpatialProduct c d u) ∧
      ∀ x, radialAngularInverse (flightFrameSpatialProduct c d u) x =
        (c + radialAngularInverse d x) * radialAngularInverse u x := by
  let P := radialAngularProductSpectrum d u
  have hP : Integrable P :=
    (hd.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hu).const_mul (radialAngularFactor : ℂ)
  refine ⟨(hu.const_mul c).add hP, fun x => ?_⟩
  have hCis : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by
    unfold cis
    fun_prop
  have hPhase {g : Space3 → ℂ} (hg : Integrable g) : Integrable (fun k => cis ⟪k,x⟫_ℝ * g k) :=
    hg.bdd_mul hCis.aestronglyMeasurable (.of_forall fun k => by
      rw [cis, Complex.norm_exp_I_mul_ofReal])
  have hSum : radialAngularInverse (flightFrameSpatialProduct c d u) x =
      c * radialAngularInverse u x + radialAngularInverse P x := by
    simp only [flight_frame_spatial_inverse_cis, flightFrameSpatialProduct, mul_add,
      mul_left_comm (cis _) c]
    rw [integral_add ((hPhase hu).const_mul c) (hPhase hP), integral_const_mul]
    ring
  rw [hSum, radialAngularInverse_product hd hu, add_mul]

theorem flight_frame_spatial_compose {c b a : ℂ} {d e f u : Space3 → ℂ}
    (hd : Integrable d) (he : Integrable e) (hf : Integrable f) (hu : Integrable u)
    (h : ∀ x, (c + radialAngularInverse d x) * (b + radialAngularInverse e x) =
      a + radialAngularInverse f x) :
    flightFrameSpatialProduct c d (flightFrameSpatialProduct b e u) =ᵐ[volume]
      flightFrameSpatialProduct a f u := by
  obtain ⟨hE, hInvE⟩ := flight_frame_spatial_product b he hu
  obtain ⟨hL, hInvL⟩ := flight_frame_spatial_product c hd hE
  obtain ⟨hR, hInvR⟩ := flight_frame_spatial_product a hf hu
  apply cis_integral_injective hL hR
  intro x
  have hx : radialAngularInverse (flightFrameSpatialProduct c d (flightFrameSpatialProduct b e u)) x =
      radialAngularInverse (flightFrameSpatialProduct a f u) x := by
    rw [hInvL, hInvE, ← mul_assoc, h x, hInvR]
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialAngularFactor
    positivity
  simp only [flight_frame_spatial_inverse_cis] at hx
  exact mul_left_cancel₀ hFactor hx

end QG.Scalar.Fields
