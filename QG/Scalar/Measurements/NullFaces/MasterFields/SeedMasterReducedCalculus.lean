import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge

/-! Slice calculus for the characteristic first-order equations. -/

noncomputable section

open Filter QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false

private theorem seedMasterReduced_radial_mul {g f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hg : DifferentiableAt ℝ g p) (hf : DifferentiableAt ℝ f p) :
    radialSliceDeriv (fun q => g q * f q) p =
      radialSliceDeriv g p * f p + g p * radialSliceDeriv f p :=
  ((seedUpper_sliceR hg).fun_mul (seedUpper_sliceR hf)).deriv

private theorem seedMasterReduced_radial_radius {f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hf : DifferentiableAt ℝ f p) :
    radialSliceDeriv (fun q => q.2 * f q) p = f p + p.2 * radialSliceDeriv f p := by
  change deriv (fun r => r*f (p.1,r)) p.2 = _
  simpa only [one_mul] using ((hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hf)).deriv

private theorem seedMasterReduced_radial_radiusSq {f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hf : DifferentiableAt ℝ f p) :
    radialSliceDeriv (fun q => q.2^2 * f q) p =
      2*p.2*f p+p.2^2*radialSliceDeriv f p := by
  have h := (((hasDerivAt_id' p.2).pow 2).fun_mul (seedUpper_sliceR hf)).deriv
  change radialSliceDeriv (fun q => q.2^2*f q) p = _ at h
  simpa [Pi.pow_apply] using h

private theorem seedMasterReduced_radial_radiusFour {f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hf : DifferentiableAt ℝ f p) :
    radialSliceDeriv (fun q => q.2^4 * f q) p =
      4*p.2^3*f p+p.2^4*radialSliceDeriv f p := by
  have h := (((hasDerivAt_id' p.2).pow 4).fun_mul (seedUpper_sliceR hf)).deriv
  change radialSliceDeriv (fun q => q.2^4*f q) p = _ at h
  simpa [Pi.pow_apply] using h

private theorem seedMasterReduced_angular_smooth {f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (angularSliceDeriv f) p := by
  have hF : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  apply (hF.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  exact (hf.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq
    (hq.differentiableAt two_ne_zero)

private theorem seedMasterReduced_radial_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : QuotientPoint → E} {p : QuotientPoint}
    (h : f =ᶠ[𝓝 p] g) : radialSliceDeriv f p = radialSliceDeriv g p :=
  (h.comp_tendsto
    (show Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) from
      (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq

private theorem seedMasterReduced_radial_const {f : QuotientPoint → ℝ} {p : QuotientPoint} (A : ℝ) :
    radialSliceDeriv (fun q => A*f q) p = A*radialSliceDeriv f p :=
  deriv_const_mul_field A

private theorem seedMasterReduced_angular_const {f : QuotientPoint → ℝ} {p : QuotientPoint} (A : ℝ) :
    angularSliceDeriv (fun q => A*f q) p = A*angularSliceDeriv f p :=
  deriv_const_mul_field A

private theorem seedMasterReduced_mixed_const {f : QuotientPoint → ℝ} {p : QuotientPoint} (A : ℝ) :
    radialSliceDeriv (angularSliceDeriv (fun q => A*f q)) p =
      A*radialSliceDeriv (angularSliceDeriv f) p := by
  rw [show angularSliceDeriv (fun q => A*f q) = fun q => A*angularSliceDeriv f q from
    funext fun _ => seedMasterReduced_angular_const A, seedMasterReduced_radial_const]

/-- Moving a factor of areal radius to the unknown changes the radial
principal part by the single first derivative of the propagation coefficient. -/
private theorem seedMasterReduced_radius_wave {D f : QuotientPoint → ℝ} {p : QuotientPoint}
    (hD : DifferentiableAt ℝ D p) (hf : ContDiffAt ℝ 2 f p) (hr : p.2 ≠ 0) :
    radialSliceDeriv (fun q => q.2^2 * D q * radialSliceDeriv f q) p / p.2 =
      radialSliceDeriv (fun q => D q * radialSliceDeriv (fun q => q.2 * f q) q) p -
        radialSliceDeriv D p * f p := by
  let X (q : QuotientPoint) := q.2*f q
  let f₁ := radialSliceDeriv f
  have hf₀ := hf.differentiableAt two_ne_zero
  have hf₁ := (radialSliceDeriv_contDiffAt (m := 1) hf).differentiableAt_one
  have hX : ContDiffAt ℝ 2 X p := contDiffAt_snd.mul hf
  have hXR : radialSliceDeriv X =ᶠ[𝓝 p] fun q => f q + q.2*f₁ q :=
    (hf.eventually (by simp)).mono fun _ hq =>
      seedMasterReduced_radial_radius (hq.differentiableAt two_ne_zero)
  have hX₁ := (hXR.eq_of_nhds : radialSliceDeriv X p = f p + p.2*f₁ p)
  have hX₂ : radialSliceDeriv (radialSliceDeriv X) p = 2*f₁ p+p.2*radialSliceDeriv f₁ p := by
    rw [seedMasterReduced_radial_congr hXR]
    have h := ((seedUpper_sliceR hf₀).fun_add ((hasDerivAt_id' p.2).fun_mul (seedUpper_sliceR hf₁))).deriv
    change radialSliceDeriv (fun q => f q + q.2*f₁ q) p = _ at h
    rw [h]
    ring
  change radialSliceDeriv (fun q => q.2^2 * D q * f₁ q) p / p.2 =
    radialSliceDeriv (fun q => D q * radialSliceDeriv X q) p - radialSliceDeriv D p * f p
  have hD₂ : DifferentiableAt ℝ (fun q : QuotientPoint => q.2^2*D q) p :=
    (differentiableAt_snd.pow 2).mul hD
  rw [seedMasterReduced_radial_mul hD₂ hf₁,
    seedMasterReduced_radial_radiusSq hD,
    seedMasterReduced_radial_mul hD (radialSliceDeriv_contDiffAt (m := 1) hX).differentiableAt_one,
    hX₁,hX₂]
  field_simp [hr]
  ring

end QG.Scalar.Laboratory
