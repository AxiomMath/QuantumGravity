import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets

/-! Differentiation of chart radius factors and restriction to the angular cut. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate d4_mul)
open private base radius dcoord dpow2 dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 950000

private theorem flatRicci_d4_congr {F G : Four → ℝ} {p : Four}
    (h : F =ᶠ[𝓝 p] G) (i : Index) : d4 F i p = d4 G i p :=
  congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) (h.fderiv_eq (𝕜 := ℝ))

private theorem flatRicci_d4_congr_germ {F G : Four → ℝ} {p : Four}
    (h : F =ᶠ[𝓝 p] G) (i : Index) : d4 F i =ᶠ[𝓝 p] d4 G i :=
  h.eventuallyEq_nhds.mono fun _ hq => flatRicci_d4_congr hq i

private theorem flatRicci_d4_radius (p : Four) : d4 radius 1 p = 1 := by
  change d4 (coordinate 1) 1 p = 1
  rw [dcoord]
  rfl

private theorem flatRicci_d4_mul_radius {f : Four → ℝ} {p : Four}
    (hf : DifferentiableAt ℝ f p) :
    d4 (fun q => -radius q*f q) 1 p = -(f p+radius p*d4 f 1 p) := by
  have hd : d4 (fun q => -radius q) 1 p = -1 := by
    change fderiv ℝ (fun q => -coordinate 1 q) p (unit4 1) = _
    rw [fderiv_fun_neg, _root_.neg_apply]
    change -d4 radius 1 p = _
    rw [flatRicci_d4_radius]
  have hR : DifferentiableAt ℝ (fun q => -radius q) p := (coordinate 1).differentiableAt.neg
  rw [d4_mul hR hf,hd]
  ring

private theorem flatRicci_d4_mul_radius_sq {f : Four → ℝ} {p : Four}
    (hf : DifferentiableAt ℝ f p) :
    d4 (fun q => (radius q)^2*f q) 1 p = 2*radius p*f p+(radius p)^2*d4 f 1 p := by
  have hR : DifferentiableAt ℝ radius p := (coordinate 1).differentiableAt
  have hR₂ : DifferentiableAt ℝ (fun q => (radius q)^2) p := hR.pow 2
  rw [d4_mul hR₂ hf,dpow2 hR]
  rw [flatRicci_d4_radius]
  ring

/-- The angular first derivative of a physical field agrees with the scaled
derivative of its normalized restriction to the same cut. -/
private theorem flatRicci_d4_cutScale {F f : Four → ℝ} {p : Four} (i : Index)
    (hi : i = 2 ∨ i = 3) (hF : DifferentiableAt ℝ F p) (hf : DifferentiableAt ℝ f p)
    (s : ℝ) (he : ∀ q, base q = base p → F q = s*f q) :
    d4 F i p = s*d4 f i p := by
  rw [flatRicci_d4_angular_congr i hi hF ((differentiableAt_const s).fun_mul hf) he]
  change (fderiv ℝ (fun q => s*f q) p) (unit4 i) = _
  rw [fderiv_const_mul hf]
  rfl

private theorem flatRicci_d4d4_cutScale {F f : Four → ℝ} {p : Four} (i j : Index)
    (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3)
    (hF : ContDiffAt ℝ 2 F p) (hf : ContDiffAt ℝ 2 f p)
    (s : ℝ) (he : ∀ q, base q = base p → F q = s*f q) :
    d4 (d4 F j) i p = s*d4 (d4 f j) i p := by
  rw [flatRicci_d4d4_angular_congr i j hi hj hF (contDiffAt_const.mul hf) he]
  have hg : DifferentiableAt ℝ (d4 f j) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have h : d4 (fun q => s*f q) j =ᶠ[𝓝 p] fun q => s*d4 f j q := by
    filter_upwards [hf.eventually (by simp)] with q hq
    change (fderiv ℝ (fun v => s*f v) q) (unit4 j) = _
    rw [fderiv_const_mul (hq.differentiableAt two_ne_zero)]
    rfl
  rw [flatRicci_d4_congr h i]
  change (fderiv ℝ (fun q => s*d4 f j q) p) (unit4 i) = _
  rw [fderiv_const_mul hg]
  rfl

/-- Differentiating the negative shift entry with its physical radius leg
twice yields the radial derivatives of the normalized shift. -/
private theorem flatRicci_d4d4_shiftRadius {U f f₁ f₂ : Four → ℝ} {p : Four}
    (hU : U =ᶠ[𝓝 p] fun q => -radius q*f q)
    (hf : ContDiffAt ℝ 2 f p) (hf₁ : DifferentiableAt ℝ f₁ p)
    (h₁ : d4 f 1 =ᶠ[𝓝 p] f₁) (h₂ : d4 f₁ 1 p = f₂ p) :
    d4 (d4 U 1) 1 p = -(2*f₁ p+radius p*f₂ p) := by
  have hFirst : d4 U 1 =ᶠ[𝓝 p] fun q => -(f q+radius q*f₁ q) := by
    filter_upwards [flatRicci_d4_congr_germ hU 1,hf.eventually (by simp),h₁] with q hq hF hq₁
    rw [hq,flatRicci_d4_mul_radius (hF.differentiableAt two_ne_zero),hq₁]
  rw [flatRicci_d4_congr hFirst 1]
  change fderiv ℝ (fun q => -(f q+radius q*f₁ q)) p (unit4 1) = _
  rw [fderiv_fun_neg, _root_.neg_apply]
  change -d4 (fun q => f q+radius q*f₁ q) 1 p = _
  have hR : DifferentiableAt ℝ radius p := (coordinate 1).differentiableAt
  rw [dadd (hf.differentiableAt two_ne_zero) (hR.fun_mul hf₁)]
  rw [d4_mul hR hf₁,flatRicci_d4_radius,
    h₁.eq_of_nhds,h₂]
  ring

end QG.Scalar.Laboratory
