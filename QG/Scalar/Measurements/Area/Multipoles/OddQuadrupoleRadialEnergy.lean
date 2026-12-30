import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverseRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The radial energy of an odd quadrupole and the exterior Volterra term. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private oddQuadrupoleCutProfile oddQuadrupoleCutProfile_contDiff from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverseRadial
open private conePrimitive conePrimitive_hasDerivAt conePrimitive_zero_below
  tensorT_zero_below tensorT_contDiff tensorT_deriv from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private quadrupole_profile_div_continuous from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial

/-- The derivative energy of the compact odd line equals the full-ray
degree-two master energy before the factor of one half. -/
theorem oddQuadrupoleCutProfile_energy (I : Band) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in 0..T, (deriv (oddQuadrupoleCutProfile T g) r)^2) =
      ∫ r in Ioi (0 : ℝ), (deriv (tensorT g) r)^2 + 6 * (tensorT g r / r)^2 := by
  let T := 2 * I.center
  let u := oddQuadrupoleCutProfile T g
  let C := conePrimitive g
  let J (r : ℝ) := ∫ s in r..T, g s / s^3
  let f (r : ℝ) := g r / r
  let a (r : ℝ) := C r / r^2
  let b (r : ℝ) := r * J r
  let E (r : ℝ) := (deriv (tensorT g) r)^2 + 6 * (tensorT g r / r)^2
  let F (r : ℝ) := 6 * (g r * f r) - 4 * (g r * a r) - 16 * (g r * b r) +
    (28 / 3) * (r * (a r)^2) + (64 / 3) * (r * (b r)^2) - (16 / 3) * (r * a r * b r)
  have hT : 0 < T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hleft (r : ℝ) (hr : r ≤ I.A) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.not_ge hr)
  have hright (r : ℝ) (hr : I.B ≤ r) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.not_ge hr)
  have hC (r : ℝ) : HasDerivAt C (g r) r := conePrimitive_hasDerivAt hg.continuous r
  have hC₀ : Continuous C := continuous_iff_continuousAt.mpr fun r => (hC r).continuousAt
  have hJ₀ : Continuous (fun r => g r / r^3) :=
    quadrupole_profile_div_continuous hg.continuous hs 3
  have hJ (r : ℝ) : HasDerivAt J (-(g r / r^3)) r :=
    intervalIntegral.integral_hasDerivAt_left (hJ₀.intervalIntegrable _ _)
      hJ₀.stronglyMeasurable.stronglyMeasurableAtFilter hJ₀.continuousAt
  have hf : Continuous f := by
    simpa only [pow_one] using quadrupole_profile_div_continuous hg.continuous hs 1
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [Iio_mem_nhds hA] with x hx
      simp [a, C, conePrimitive_zero_below hA.le hleft hx.le]
    · exact hC₀.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ hr)
  have hb : Continuous b := continuous_id.mul
    (continuous_iff_continuousAt.mpr fun r => (hJ r).continuousAt)
  have hF : Continuous F := by unfold F; fun_prop
  have hU : ContDiff ℝ 1 u := oddQuadrupoleCutProfile_contDiff I hg hs
  have hTensor : ContDiff ℝ 1 (tensorT g) := tensorT_contDiff hg hA hleft
  have hTensor' : Continuous (fun r => tensorT g r / r) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [Iio_mem_nhds hA] with x hx
      simp [tensorT_zero_below hA.le hleft hx.le]
    · exact hTensor.continuous.continuousAt.div continuousAt_id hr
  have hE : Continuous E :=
    ((hTensor.continuous_deriv (by decide)).pow 2).add ((hTensor'.pow 2).const_mul 6)
  have hEeq (r : ℝ) (hr : 0 < r) : E r =
      (deriv g r - 2 * f r + 2 * a r)^2 + 6 * (f r - 2 * a r)^2 := by
    unfold E
    rw [tensorT_deriv hg hr.ne']
    simp only [tensorT, f, a, C, conePrimitive]
    field_simp [hr.ne']
  have hFd (r : ℝ) (hr : 0 < r) : HasDerivAt F ((deriv u r)^2 - E r) r := by
    have hR := hasDerivAt_id' r
    have hg' := (hg.differentiable (by decide) r).hasDerivAt
    have hf' := hg'.div hR hr.ne'
    have ha' := (hC r).div (hR.pow 2) (pow_ne_zero 2 hr.ne')
    have hb' := hR.mul (hJ r)
    have hu' := hg'.sub (((hR.pow 2).const_mul 4).mul (hJ r))
    change HasDerivAt u _ r at hu'
    have h := ((((((hg'.mul hf').const_mul 6).sub ((hg'.mul ha').const_mul 4)).sub
      ((hg'.mul hb').const_mul 16)).add ((hR.mul (ha'.pow 2)).const_mul (28 / 3))).add
      ((hR.mul (hb'.pow 2)).const_mul (64 / 3))).sub
      (((hR.mul ha').mul hb').const_mul (16 / 3))
    refine h.congr_deriv ?_
    rw [hu'.deriv, hEeq r hr]
    simp only [f, a, Pi.pow_apply, Pi.mul_apply, Pi.div_apply]
    ring_nf
    field_simp [hr.ne']
    ring
  have hF₀ : F 0 = 0 := by simp [F, hleft 0 hA.le]
  have hFT : F T = (28 / 3) * C T ^ 2 / T^3 := by
    simp [F, b, J, a, hright T hB.le]
    field_simp [hT.ne']
  have hU' : Continuous (fun r => (deriv u r)^2) := (hU.continuous_deriv (by decide)).pow 2
  have hfinite := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF.continuousOn
    (fun r hr => hFd r hr.1) ((hU'.sub hE).intervalIntegrable 0 T)
  rw [hFT, hF₀, sub_zero, intervalIntegral.integral_sub (hU'.intervalIntegrable _ _)
    (hE.intervalIntegrable _ _)] at hfinite
  have hExt (r : ℝ) (hr : r ∈ Ioi T) : E r = (28 * C T^2) * r ^ (-4 : ℝ) := by
    have hr' : 0 < r := hT.trans hr
    have hg₀ : g r = 0 := hright r (hB.trans hr).le
    have hg' : deriv g r = 0 := by
      have he : g =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (hB.trans hr)] with x hx
        exact hright x hx.le
      rw [he.deriv_eq, deriv_const]
    have hConst : C r = C T := by
      have hz : (∫ x in T..r, g x) = 0 := intervalIntegral.integral_zero_ae
        (ae_of_all _ fun x hx => hright x (by
          rw [uIoc_of_le hr.le] at hx
          exact hB.le.trans hx.1.le))
      change (∫ x in 0..r, g x) = ∫ x in 0..T, g x
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable 0 T) (hg.continuous.intervalIntegrable T r), hz, add_zero]
    rw [hEeq r hr', Real.rpow_neg hr'.le, Real.rpow_ofNat]
    simp only [f, a, hConst, hg₀, hg', zero_div, mul_zero, sub_zero, zero_sub]
    field_simp [hr'.ne']
    ring
  have hintR := integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT
  have hTail : (∫ r in Ioi T, E r) = (28 / 3) * C T^2 / T^3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hExt, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT]
    norm_num [Real.rpow_neg hT.le, Real.rpow_natCast]
    ring
  change (∫ r in 0..T, (deriv u r)^2) = ∫ r in Ioi (0 : ℝ), E r
  rw [← Ioc_union_Ioi_eq_Ioi hT.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hE.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      ((hintR.const_mul (28 * C T^2)).congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => (hExt r hr).symm))),
    ← intervalIntegral.integral_of_le hT.le, hTail]
  linarith

end QG.Scalar.Laboratory
