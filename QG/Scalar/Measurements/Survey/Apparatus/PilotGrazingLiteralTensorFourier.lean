import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorFourier
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel

/-! The Cartesian Fourier identity on the literal reciprocal labels. -/

noncomputable section

open Filter Set
open scoped ContDiff SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private complexify from QG.Boson.Labels.Fourier
open private rawInput_smooth rawInput_zero_off raw_zero_off from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The original real, compactly supported scalar profile as a test. -/
def grazingLiteralScalarTest (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) (z ξ : Space3) {d : ℝ} (hd : 0 < d) (sine : Bool) : Test :=
  (HasCompactSupport.intro (grazingDilatedSupport_compact hH z d) (fun x hx =>
    Complex.ofReal_eq_zero.mp (rawInput_zero_off b hb z ξ hd sine x hx))).toSchwartzMap
    (Complex.reCLM.contDiff.comp (rawInput_smooth b z ξ d sine))

@[simp] theorem grazingLiteralScalarTest_apply (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) (z ξ : Space3) {d : ℝ} (hd : 0 < d) (sine : Bool) (x : Space3) :
    grazingLiteralScalarTest b hH hb z ξ hd sine x = grazingRealModulatedBump b z ξ d sine x := by
  apply Complex.ofReal_re

private theorem derivative_zero_off {U : Set Space3} (hU : IsClosed U)
    {f : Space3 → ℂ} (hf : ∀ x ∉ U, f x = 0) (i : Axis) (x : Space3) (hx : x ∉ U) :
    grazingD i f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy
    exact hf y hy
  rw [grazingD, he.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem angular_zero_off {U : Set Space3} (hU : IsClosed U)
    {f : Space3 → ℂ} (hf : ∀ x ∉ U, f x = 0) (i : Axis) (x : Space3) (hx : x ∉ U) :
    grazingAngular i f x = 0 := by
  simp [grazingAngular, derivative_zero_off hU hf _ x hx]

private theorem polynomial_zero_off {U : Set Space3} (hU : IsClosed U)
    {f : Space3 → ℂ} (hf : ∀ x ∉ U, f x = 0)
    (i j : Axis) (x : Space3) (hx : x ∉ U) :
    grazingPolynomialTensor i j f x = 0 := by
  have hEuler (y : Space3) (hy : y ∉ U) : grazingEulerShift f y = 0 := by
    simp [grazingEulerShift, grazingEuler, hf y hy, derivative_zero_off hU hf _ y hy]
  have hLap (y : Space3) (hy : y ∉ U) : grazingLaplace f y = 0 := by
    simp [grazingLaplace, derivative_zero_off hU (derivative_zero_off hU hf _) _ y hy]
  simp [grazingPolynomialTensor, angular_zero_off hU hLap _ x hx,
    derivative_zero_off hU (angular_zero_off hU hEuler _) _ x hx]

theorem grazingLiteralTT_eq_schwartzTensor
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) (i j : Axis) :
    complexify ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann).val i j) =
      ((((d * Real.sqrt d)⁻¹ * w⁻¹ * (K ^ 3)⁻¹ : ℝ) : ℂ)) •
        grazingSchwartzTensor i j (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)) := by
  ext x
  let f := fun y => (grazingRealModulatedBump b z ξ d sine y : ℂ)
  have hinput :
      (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine) : Space3 → ℂ) = f := by
    funext y
    change (grazingLiteralScalarTest b hH hb z ξ hd sine y : ℂ) = f y
    rw [grazingLiteralScalarTest_apply]
  have hlhs :
      complexify ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann).val i j) x =
        grazingRawRealTensorComponent χ i j b z ξ d K w sine x :=
    grazingLiteralTT_component χ b hH hb z ξ hd K w sine hann i j x
  rw [hlhs]
  simp only [smul_apply, smul_eq_mul, grazingSchwartzTensor_apply, hinput]
  by_cases hx : x ∈ grazingDilatedSupport H z d
  · unfold grazingRawRealTensorComponent
    rw [show (fun q => (grazingRealModulatedBump b z ξ d sine q : ℂ)) = f from rfl,
      grazingCartesianTensor_eq_polynomial_on_annulus χ (rawInput_smooth b z ξ d sine) (hann x hx)]
    simp [Complex.ofReal_mul, f]
  · rw [polynomial_zero_off (grazingDilatedSupport_compact hH z d).isClosed
      (rawInput_zero_off b hb z ξ hd sine) i j x hx, mul_zero]
    exact raw_zero_off χ i j b hH hb z ξ hd K w sine x hx

/-- Physical scalar-to-tensor Fourier intertwining on a raw column of the
literal register. The standing-wave signs and the exact position scale
remain in the original real scalar profile. -/
theorem grazingLiteralTT_fourierAngular
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    (i j : Axis) {k : Space3} (hk : k ≠ 0) :
    let F := grazingComplexFourier (complexify (grazingLiteralScalarTest b hH hb z ξ hd sine))
    let A : ℂ := (((d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹ : ℝ) : ℂ)
    fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice) k (tt i j) =
      A * (Complex.I * grazingRadiusSquare k * ∑ a : Axis, ∑ b : Axis,
        (Project k i a : ℂ) * (Project k j b : ℂ) *
          (grazingD a (grazingAngular b F) k + grazingD b (grazingAngular a F) k)) := by
  dsimp only
  change transform ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann).val i j) k = _
  rw [← grazingComplexFourier_real,
    grazingLiteralTT_eq_schwartzTensor χ b hH hb z ξ hd K w sine hann i j, map_smul,
    smul_apply, smul_eq_mul, grazingComplexFourier_tensor i j _ hk]

end QG.Scalar.Laboratory.NativePilotAdmission
