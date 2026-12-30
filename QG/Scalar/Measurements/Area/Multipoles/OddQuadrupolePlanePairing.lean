import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlane
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleRadial

/-! For a transverse momentum mode, the actual canonical angular and tensor
normalizations give the exact fixed-mark pairing at each radial cutoff. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private plane from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private markFrequency markFrequency_ne_zero rayExp rayIntegral rayMomentOne rayMomentTwo markFrequency_rayExp
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private profilePrimitive reciprocalKernelPrimitive from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleRadial
open private integral_eq_at_right_of_zero from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-- A single physical Fourier mode after the odd angular projection and
the time derivative in the master field. The scalar argument is affine
distance from the marked tip. -/
def oddQuadrupoleFixedMarkPlane (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (k : Space3) (T r : ℝ) : ℂ :=
  cis (-‖k‖ * (T-r)) * (((-Complex.I * (‖k‖ : ℂ)) * (r : ℂ)^2 / Real.sqrt 12) *
    (∫ n : Angle,
      ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
        plane k (r • n.val) ∂solid))

private theorem oddQuadrupoleFixedMarkPlane_eq (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0)
    (T : ℝ) {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleFixedMarkPlane H j Z k T r =
      (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
        ((-1 / (‖k‖ : ℂ)^2) * scalarDipoleMarkCharacteristic k (-T)) *
          scalarQuadrupoleRadialCone (markFrequency k) r := by
  unfold oddQuadrupoleFixedMarkPlane
  rw [oddQuadrupoleCanonicalPlane H j Z hZ htr hk hZk hr,
    scalarQuadrupoleZonalPlane_eq hk hr]
  let C : ℂ := ↑(dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)))
  calc
    _ = (C * (-1 / (‖k‖ : ℂ)^2)) *
        (cis (-‖k‖ * (T-r)) * scalarQuadrupoleRaisedPlane k r) := by
      dsimp only [C]
      ring
    _ = _ := by rw [scalarQuadrupoleRaisedPlane_onCone hk T]; ring

/-- The fixed-mark radial derivative after removing the angular contraction
and the phase at the original tip. -/
def oddQuadrupoleRaySlope (k : Space3) (r : ℝ) : ℂ :=
  let j := markFrequency k
  rayExp j r + 6 * rayMomentOne j r / (r : ℂ)^2 - 12 * rayMomentTwo j r / (r : ℂ)^3

private theorem markFrequency_square_div_four (k : Space3) :
    markFrequency k ^ 2 / 4 = -(‖k‖ : ℂ)^2 := by
  unfold markFrequency
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual angular contraction supplies the coefficient of the
normalized radial slope for every nonzero transverse Fourier mode. -/
theorem oddQuadrupoleFixedMarkPlane_hasDerivAt (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0)
    (T : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (oddQuadrupoleFixedMarkPlane H j Z k T)
      (((dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
        scalarDipoleMarkCharacteristic k (-T)) * oddQuadrupoleRaySlope k r) r := by
  let C := (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ)
  let D := C * ((-1 / (‖k‖ : ℂ)^2) * scalarDipoleMarkCharacteristic k (-T))
  have he : oddQuadrupoleFixedMarkPlane H j Z k T =ᶠ[𝓝 r]
      fun s => D * scalarQuadrupoleRadialCone (markFrequency k) s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact oddQuadrupoleFixedMarkPlane_eq H j Z hZ htr hk hZk T hs
  have h := ((scalarQuadrupoleRadialCone_hasDerivAt (markFrequency_ne_zero hk) hr).const_mul
    D).congr_of_eventuallyEq he
  refine h.congr_deriv ?_
  change D * (markFrequency k ^ 2 / 4 * oddQuadrupoleRaySlope k r) = _
  rw [markFrequency_square_div_four]
  have hq : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  dsimp only [D, C]
  field_simp [hq]

/-- Exact pairing for the actual angular readout of a TT Fourier mode,
at unchanged mark and with the entire tensor primitive up to the cutoff.
The endpoint term is the explicitly displayed primitive at that cutoff. -/
theorem oddQuadrupoleFixedMarkPlane_cutoffFlux (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0)
    (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) {a R : ℝ} (ha : 0 < a) (haR : a < R)
    (h0 : ∀ r ≤ a, g r = 0) :
    (∫ r in a..R, deriv (oddQuadrupoleFixedMarkPlane H j Z k T) r * (tensorT g r : ℂ)) =
      ((dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
        scalarDipoleMarkCharacteristic k (-T)) *
        ((∫ r in 0..R, cis (‖k‖ * (2*r)) *
          ((g r - 4*r^2 * (∫ s in r..R, g s / s^3)) : ℝ)) -
          2 * (profilePrimitive g R : ℂ) * reciprocalKernelPrimitive (markFrequency k) R) := by
  let C := (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ)
  let D := C * ((-1 / (‖k‖ : ℂ)^2) * scalarDipoleMarkCharacteristic k (-T))
  let N := scalarQuadrupoleRadialCone (markFrequency k)
  have hderiv (r : ℝ) (hr : 0 < r) :
      deriv (oddQuadrupoleFixedMarkPlane H j Z k T) r = D * deriv N r := by
    have he : oddQuadrupoleFixedMarkPlane H j Z k T =ᶠ[𝓝 r] fun s => D * N s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact oddQuadrupoleFixedMarkPlane_eq H j Z hZ htr hk hZk T hs
    rw [he.deriv_eq]
    exact ((((scalarQuadrupoleRadialCone_hasDerivAt (markFrequency_ne_zero hk) hr).differentiableAt :
      DifferentiableAt ℝ N r).hasDerivAt).const_mul D).deriv
  have hF :
      (∫ r in a..R, deriv (oddQuadrupoleFixedMarkPlane H j Z k T) r * (tensorT g r : ℂ)) =
        D * ∫ r in a..R, deriv N r * (tensorT g r : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le haR.le] at hr
    dsimp only
    rw [hderiv r (ha.trans_le hr.1), mul_assoc]
  have hq : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  rw [hF, show N = scalarQuadrupoleRadialCone (markFrequency k) from rfl,
    scalarQuadrupoleRadialCone_tensorT_cutoff_flux (markFrequency_ne_zero hk) hg ha haR h0]
  simp only [markFrequency_rayExp, markFrequency_square_div_four, D, C]
  field_simp [hq]
  ring_nf

theorem reciprocalKernelPrimitive_tendsto_zero (k : Space3) :
    Tendsto (reciprocalKernelPrimitive (markFrequency k)) atTop (𝓝 0) := by
  let j := markFrequency k
  let E := rayExp j
  let w := fun r : ℝ => (r : ℂ)⁻¹
  have hE (r : ℝ) : ‖E r‖ = 1 := by
    dsimp only [E, j]
    rw [markFrequency_rayExp]
    exact Complex.norm_exp_I_mul_ofReal _
  have hW : Tendsto w atTop (𝓝 0) := by
    simpa only [w, Complex.ofReal_zero, Complex.ofReal_inv] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hEW : Tendsto (fun r => E r * w r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_mul, hE, one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp hW
  have hJ₀ : Tendsto (fun r => rayIntegral j r / (r : ℂ)) atTop (𝓝 0) := by
    have h := (hEW.sub hW).div_const j
    simp only [sub_zero, zero_div] at h
    refine h.congr ?_
    intro r
    unfold rayIntegral E w
    simp only [div_eq_mul_inv]
    ring
  have hJ₁ : Tendsto (fun r => rayMomentOne j r / (r : ℂ)^2) atTop (𝓝 0) := by
    have h := (hEW.sub (hJ₀.mul hW)).div_const j
    simp only [mul_zero, sub_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [rayMomentOne, E, w]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hJ₂ : Tendsto (fun r => rayMomentTwo j r / (r : ℂ)^3) atTop (𝓝 0) := by
    have h := (hEW.sub ((hJ₁.mul hW).const_mul 2)).div_const j
    simp only [mul_zero, sub_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [rayMomentTwo, E, w]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have h := (hJ₂.const_mul 4).sub (hJ₁.const_mul 3)
  simp only [mul_zero, sub_zero] at h
  refine h.congr ?_
  intro r
  simp only [reciprocalKernelPrimitive, j]
  ring

/-- The positive-exponent transform on the physical momentum ray. -/
def oddQuadrupolePositiveTransform (g : ℝ → ℝ) (k : Space3) : ℂ :=
  ∫ r in Ioi (0 : ℝ), cis (‖k‖ * (2*r)) * (oddQuadrupoleRadialProfile g r : ℂ)

theorem oddQuadrupolePositiveTransform_eq_of_cutoff (k : Space3)
    {g : ℝ → ℝ} {b R : ℝ} (hR : 0 ≤ R) (hbR : b ≤ R)
    (hb : ∀ r ≥ b, g r = 0) :
    (∫ r in 0..R, cis (‖k‖ * (2*r)) *
      ((g r - 4*r^2 * (∫ s in r..R, g s / s^3)) : ℝ)) = oddQuadrupolePositiveTransform g k := by
  rw [intervalIntegral.integral_of_le hR, oddQuadrupolePositiveTransform]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun r hr => by
      have hrR : R < r := not_le.mp (fun h => hr.2 ⟨hr.1,h⟩)
      rw [oddQuadrupoleRadialProfile_zero_above hb (hbR.trans hrR.le),
        Complex.ofReal_zero, mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hmoment : (∫ s in r..R, g s / s^3) = ∫ s in Ioi r, g s / s^3 := by
    rw [intervalIntegral.integral_of_le hr.2]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro s hs
    have hsR : R < s := not_le.mp (fun h => hs.2 ⟨hs.1,h⟩)
    rw [hb s (hbR.trans hsR.le), zero_div]
  simp only [oddQuadrupoleRadialProfile, hmoment]

/-- The full plane pairing with a compact input strain and its uncut
reciprocal tensor tail, in the sense of the radial cutoff limit. -/
theorem oddQuadrupoleFixedMarkPlane_tendstoFlux (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0)
    (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, g r = 0) (hb : ∀ r ≥ b, g r = 0) :
    Tendsto (fun R => ∫ r in a..R,
        deriv (oddQuadrupoleFixedMarkPlane H j Z k T) r * (tensorT g r : ℂ)) atTop
      (𝓝 (((dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
          scalarDipoleMarkCharacteristic k (-T)) * oddQuadrupolePositiveTransform g k)) := by
  let C := (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
    scalarDipoleMarkCharacteristic k (-T)
  let J := oddQuadrupolePositiveTransform g k
  have hD := (((reciprocalKernelPrimitive_tendsto_zero k).const_mul
    (2 * (profilePrimitive g b : ℂ))).const_sub J).const_mul C
  simp only [mul_zero, sub_zero] at hD
  refine hD.congr' ?_
  filter_upwards [eventually_gt_atTop (max a b)] with R hR
  have haR := (le_max_left a b).trans_lt hR
  have hbR := (le_max_right a b).trans hR.le
  have hP : profilePrimitive g R = profilePrimitive g b :=
    integral_eq_at_right_of_zero hg hb hbR
  rw [oddQuadrupoleFixedMarkPlane_cutoffFlux H j Z hZ htr hk hZk T hg ha haR h0,
    hP,
    oddQuadrupolePositiveTransform_eq_of_cutoff k (ha.trans haR).le hbR hb]

end QG.Scalar.Laboratory
