import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlane

/-! The positive-radius radial equation for the mixed odd plane projection. -/

noncomputable section
open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null Filter
open scoped Matrix Topology

namespace QG.Scalar.Laboratory

open private radialPlane radialPlaneD radialPlane_hasDeriv radialPlaneD_hasDeriv
  dipoleRaise dipoleRaiseD plane from QG.Scalar.Measurements.Area.Modular.AreaFlux

private def mixedRadial (k : Space3) (r : ℝ) : ℂ :=
  (-(‖k‖ : ℂ)^2 / (r : ℂ)^2 + 3 / (r : ℂ)^4) * radialPlane k r -
    3 / (r : ℂ)^3 * radialPlaneD k r

private def mixedRadialD (k : Space3) (r : ℝ) : ℂ :=
  (5 * (‖k‖ : ℂ)^2 / (r : ℂ)^3 - 12 / (r : ℂ)^5) * radialPlane k r +
    (-(‖k‖ : ℂ)^2 / (r : ℂ)^2 + 12 / (r : ℂ)^4) * radialPlaneD k r

private theorem mixedRadial_eq_raised (k : Space3) {r : ℝ} (hr : 0 < r) :
    mixedRadial k r = scalarQuadrupoleRaisedPlane k r / (r : ℂ)^2 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold mixedRadial scalarQuadrupoleRaisedPlane dipoleRaiseD dipoleRaise
  field_simp
  ring

private theorem complex_const_div_pow_hasDeriv (c : ℂ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => c / (t : ℂ)^m)
      (-(m : ℂ) * c / (r : ℂ)^(m + 1)) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h := (hasDerivAt_const r c).div ((hasDerivAt_id' r).ofReal_comp.pow m) (pow_ne_zero m hr')
  apply h.congr_deriv
  simp only [Complex.ofReal_one, mul_one, zero_mul, zero_sub, pow_add, pow_one]
  rcases m with _ | m
  · simp
  · simp only [Nat.succ_sub_one, pow_succ]
    field_simp
    change -(c * ((r : ℂ) ^ m) ^ 2 * (r : ℂ) ^ 2) =
      -(c * ((r : ℂ) ^ m * (r : ℂ)) ^ 2)
    ring

private theorem mixedRadial_hasDeriv (k : Space3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mixedRadial k) (mixedRadialD k r) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc := fun c m => complex_const_div_pow_hasDeriv c m hr
  have h := (((hc (-(‖k‖ : ℂ)^2) 2).add (hc 3 4)).mul (radialPlane_hasDeriv k r)).sub
    ((hc 3 3).mul (radialPlaneD_hasDeriv k hr))
  change HasDerivAt (mixedRadial k) _ r at h
  apply h.congr_deriv
  unfold mixedRadialD
  norm_num
  field_simp
  ring

private theorem mixedRadialD_hasDeriv (k : Space3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mixedRadialD k)
      (-(‖k‖ : ℂ)^2 * mixedRadial k r - 4 / (r : ℂ) * mixedRadialD k r +
        4 / (r : ℂ)^2 * mixedRadial k r) r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc := fun c m => complex_const_div_pow_hasDeriv c m hr
  have h := (((hc (5 * (‖k‖ : ℂ)^2) 3).sub (hc 12 5)).mul (radialPlane_hasDeriv k r)).add
    (((hc (-(‖k‖ : ℂ)^2) 2).add (hc 12 4)).mul (radialPlaneD_hasDeriv k hr))
  change HasDerivAt (mixedRadialD k) _ r at h
  apply h.congr_deriv
  unfold mixedRadial mixedRadialD
  norm_num
  field_simp
  ring

/-- Mixed position projection with the same odd one-form as the velocity read. -/
def oddQuadrupoleMixedPlane (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle,
    ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
      plane k (r • n.val) ∂solid

private def mixedPlaneCoefficient (H : Harmonics) (j : Fin 5) (Z : Mat3) (k : Space3) : ℂ :=
  -(Real.sqrt 12 : ℂ) * (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) /
    ((-Complex.I * (‖k‖ : ℂ)) * (‖k‖ : ℂ)^2)

private theorem oddQuadrupoleMixedPlane_eq (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0)
    (hZk : Z *ᵥ k.ofLp = 0) {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleMixedPlane H j Z k r = mixedPlaneCoefficient H j Z k * mixedRadial k r := by
  have hk' : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs : (Real.sqrt 12 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hf : ((-Complex.I * (‖k‖ : ℂ)) * (r : ℂ)^2 / Real.sqrt 12) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk')
      (pow_ne_zero 2 hr')) hs
  apply mul_left_cancel₀ hf
  have h := oddQuadrupoleCanonicalPlane H j Z hZ htr hk hZk hr
  change _ * oddQuadrupoleMixedPlane H j Z k r = _ at h
  rw [h, scalarQuadrupoleZonalPlane_eq hk hr, mixedRadial_eq_raised k hr]
  unfold mixedPlaneCoefficient
  field_simp [Complex.I_ne_zero]

/-- The free radial wave equation for the actual odd mixed projection
of a symmetric, traceless and momentum-transverse polarization. -/
theorem oddQuadrupoleMixedPlane_radial_equation
    (H : Harmonics) (j : Fin 5) (Z : Mat3) (hZ : Z.IsSymm) (htr : Z.trace = 0)
    {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0) {r : ℝ} (hr : 0 < r) :
    let q := oddQuadrupoleMixedPlane H j Z k
    deriv (deriv q) r = -(‖k‖ : ℂ)^2 * q r -
      4 / (r : ℂ) * deriv q r + 4 / (r : ℂ)^2 * q r := by
  let q := oddQuadrupoleMixedPlane H j Z k
  let A := mixedPlaneCoefficient H j Z k
  have he (t : ℝ) (ht : 0 < t) : q =ᶠ[𝓝 t] (fun u => A * mixedRadial k u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact oddQuadrupoleMixedPlane_eq H j Z hZ htr hk hZk hu
  have hd (t : ℝ) (ht : 0 < t) : deriv q t = A * mixedRadialD k t :=
    (he t ht).deriv_eq.trans (((mixedRadial_hasDeriv k ht).const_mul A).deriv)
  have hD : deriv q =ᶠ[𝓝 r] (fun t => A * mixedRadialD k t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact hd t ht
  dsimp only
  change deriv (deriv q) r = -(‖k‖ : ℂ)^2 * q r -
    4 / (r : ℂ) * deriv q r + 4 / (r : ℂ)^2 * q r
  rw [hD.deriv_eq, ((mixedRadialD_hasDeriv k hr).const_mul A).deriv, hd r hr, (he r hr).eq_of_nhds]
  ring

end QG.Scalar.Laboratory
