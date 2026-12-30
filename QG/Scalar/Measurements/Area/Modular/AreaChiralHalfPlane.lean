import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-sided Fourier uniqueness at the boundary of the Laplace half-plane. -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology FourierTransform

namespace QG.Scalar.Laboratory

open private line_fourier_ae_eq_L2 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private abbrev rightClosed : Set ℂ := {z | 0 ≤ z.re}

private def laplaceKernel (p : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(p : ℂ) * z)

private theorem laplaceKernel_deriv (p : ℝ) (z : ℂ) :
    HasDerivAt (laplaceKernel p) (-(p : ℂ) * laplaceKernel p z) z := by
  change HasDerivAt (fun w : ℂ => Complex.exp (-(p : ℂ) * w))
    (-(p : ℂ) * Complex.exp (-(p : ℂ) * z)) z
  have h := ((hasDerivAt_id z).const_mul (-(p : ℂ))).cexp
  simp only [id_eq, mul_one] at h
  rwa [mul_comm (Complex.exp _)] at h

private theorem laplaceKernel_norm {p : ℝ} (hp : 0 ≤ p) {z : ℂ} (hz : z ∈ rightClosed) :
    ‖laplaceKernel p z‖ ≤ 1 := by
  simp only [laplaceKernel, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp hz))

private theorem convex_rightClosed : Convex ℝ rightClosed :=
  (convex_Ici (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap

private theorem laplaceKernel_sub {p : ℝ} (hp : 0 ≤ p) {z w : ℂ}
    (hz : z ∈ rightClosed) (hw : w ∈ rightClosed) :
    ‖laplaceKernel p w - laplaceKernel p z‖ ≤ p * ‖w - z‖ := by
  apply convex_rightClosed.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (laplaceKernel_deriv p x).hasDerivWithinAt.hasFDerivWithinAt) _ hz hw
  intro x hx
  simp only [ContinuousLinearMap.norm_toSpanSingleton, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (laplaceKernel_norm hp hx)

/-- The boundary integral on the original positive Lebesgue axis. -/
def areaChiralLaplace (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ p in Ioi (0 : ℝ), g p * laplaceKernel p z

private theorem laplaceKernel_integrable {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi (0 : ℝ))) {z : ℂ} (hz : z ∈ rightClosed) :
    IntegrableOn (fun p => g p * laplaceKernel p z) (Ioi (0 : ℝ)) := by
  have hc : Continuous (fun p : ℝ => laplaceKernel p z) := by
    unfold laplaceKernel
    fun_prop
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  change ‖g p * laplaceKernel p z‖ ≤ ‖g p‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (laplaceKernel_norm hp.le hz)

private theorem laplaceKernel_slope_le {g : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    {z w : ℂ} (hz : z ∈ rightClosed) (hw : w ∈ rightClosed) :
    ‖slope (fun u => g p * laplaceKernel p u) z w‖ ≤ ‖(p : ℂ) * g p‖ := by
  by_cases h : w = z
  · simpa only [h, slope_same, norm_zero] using norm_nonneg ((p : ℂ) * g p)
  rw [slope, vsub_eq_sub, smul_eq_mul, ← mul_sub, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp]
  have hn : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  calc
    ‖w - z‖⁻¹ * (‖g p‖ * ‖laplaceKernel p w - laplaceKernel p z‖) ≤
        ‖w - z‖⁻¹ * (‖g p‖ * (p * ‖w - z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (laplaceKernel_sub hp.le hz hw)
        (norm_nonneg _)) (inv_nonneg.mpr hn.le)
    _ = p * ‖g p‖ := by field_simp

private theorem areaChiralLaplace_hasDerivWithinAt {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hp : IntegrableOn (fun p : ℝ => (p : ℂ) * g p) (Ioi (0 : ℝ))) {z : ℂ}
    (hz : z ∈ rightClosed) :
    HasDerivWithinAt (areaChiralLaplace g)
      (∫ p in Ioi (0 : ℝ), -((p : ℂ) * g p) * laplaceKernel p z) rightClosed z := by
  let l := 𝓝[rightClosed \ {z}] z
  have hw : ∀ᶠ w in l, w ∈ rightClosed :=
    eventually_nhdsWithin_of_forall fun _ h => h.1
  have hlim : Tendsto (fun w => ∫ p in Ioi (0 : ℝ),
        slope (fun u => g p * laplaceKernel p u) z w) l
      (𝓝 (∫ p in Ioi (0 : ℝ), -((p : ℂ) * g p) * laplaceKernel p z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun p : ℝ => ‖(p : ℂ) * g p‖)
    · filter_upwards [hw] with w hw
      simp only [slope]
      exact ((laplaceKernel_integrable hg hw).aestronglyMeasurable.sub
        (laplaceKernel_integrable hg hz).aestronglyMeasurable).const_smul ((w - z)⁻¹)
    · filter_upwards [hw] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      exact laplaceKernel_slope_le hp hz hw
    · exact hp.norm
    · exact Eventually.of_forall fun p =>
        (by
          have h := ((laplaceKernel_deriv p z).const_mul (g p)).hasDerivWithinAt
            (s := rightClosed)
          rw [hasDerivWithinAt_iff_tendsto_slope] at h
          have he : g p * (-(p : ℂ) * laplaceKernel p z) =
              -((p : ℂ) * g p) * laplaceKernel p z := by ring
          rw [← he]
          exact h)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hlim.congr'
  filter_upwards [hw] with w hw
  simp only [slope, vsub_eq_sub, integral_smul, integral_sub (laplaceKernel_integrable hg hw)
    (laplaceKernel_integrable hg hz), areaChiralLaplace]

private theorem derivative_at_imaginary_axis {F : ℂ → ℂ} {a b : ℝ}
    (hZero : ∀ y ∈ Ioo a b, F ((y : ℂ) * I) = 0)
    {z : ℂ} (hz : z.re = 0) (hs : z.im ∈ Ioo a b) {d : ℂ}
    (h : HasDerivWithinAt F d rightClosed z) : d = 0 := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have hL (y : ℝ) : L y = (y : ℂ) * I := rfl
  have heq : L z.im = z := by
    rw [hL]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  have hm : MapsTo L (Ioo a b) rightClosed := by
    intro y _
    change 0 ≤ (L y).re
    rw [hL]
    simp [Complex.mul_re]
  have hAt : HasDerivWithinAt F d rightClosed (L z.im) := by rw [heq]; exact h
  have hComp := (hAt.hasFDerivWithinAt.restrictScalars ℝ).comp z.im
    (L.hasFDerivAt.hasFDerivWithinAt (s := Ioo a b)) hm
  have hD := hComp.hasFDerivAt (isOpen_Ioo.mem_nhds hs)
  have hF : (F ∘ L) =ᶠ[𝓝 z.im] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    change F (L x) = 0
    rw [hL]
    exact hZero x hx
  have hEq := (hD.congr_of_eventuallyEq hF.symm).unique (hasFDerivAt_const (c := (0 : ℂ)) z.im)
  have hAtOne := congrArg (fun P : ℝ →L[ℝ] ℂ => P 1) hEq
  change L 1 * d = 0 at hAtOne
  rw [hL, Complex.ofReal_one, one_mul] at hAtOne
  exact (mul_eq_zero.mp hAtOne).resolve_left I_ne_zero

/-- A Laplace boundary function with one integrable frequency moment
vanishes on the whole closed half-plane if it vanishes on a nonempty
open segment of its imaginary boundary. -/
theorem areaChiralLaplace_eq_zero_of_segment {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hp : IntegrableOn (fun p : ℝ => (p : ℂ) * g p) (Ioi (0 : ℝ))) {a b : ℝ} (hab : a < b)
    (hZero : ∀ y ∈ Ioo a b, areaChiralLaplace g ((y : ℂ) * I) = 0) :
    EqOn (areaChiralLaplace g) 0 {z | 0 ≤ z.re} := by
  let F := areaChiralLaplace g
  let G (z : ℂ) := if 0 ≤ z.re then F z else 0
  let strip : Set ℂ := {z | z.im ∈ Ioo a b}
  let rightOpen : Set ℂ := {z | 0 < z.re}
  have hsOpen : IsOpen strip := isOpen_Ioo.preimage Complex.continuous_im
  have hsConvex : Convex ℝ strip := (convex_Ioo a b).linear_preimage Complex.imCLM.toLinearMap
  have hrOpen : IsOpen rightOpen := isOpen_Ioi.preimage Complex.continuous_re
  have hrConvex : Convex ℝ rightOpen := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hDf : DifferentiableOn ℂ F rightOpen := by
    intro z hz
    exact ((areaChiralLaplace_hasDerivWithinAt hg hp
      (show z ∈ rightClosed from le_of_lt (show 0 < z.re from hz))).hasDerivAt
      (mem_of_superset (hrOpen.mem_nhds hz) fun w hx =>
        show 0 ≤ w.re from le_of_lt (show 0 < w.re from hx))).differentiableAt.differentiableWithinAt
  have hDG : DifferentiableOn ℂ G strip := by
    intro z hz
    by_cases hpos : 0 < z.re
    · refine ((hDf z hpos).differentiableAt (hrOpen.mem_nhds hpos)).congr_of_eventuallyEq ?_
        |>.differentiableWithinAt
      filter_upwards [hrOpen.mem_nhds hpos] with w hw
      exact ite_eq_left (le_of_lt hw)
    by_cases hneg : z.re < 0
    · have hL : {w : ℂ | w.re < 0} ∈ 𝓝 z :=
        (isOpen_Iio.preimage Complex.continuous_re).mem_nhds hneg
      exact ((differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (by
        filter_upwards [hL] with w hw
        exact ite_eq_right (not_le.mpr hw))).differentiableWithinAt
    have haxis : z.re = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
    have h := areaChiralLaplace_hasDerivWithinAt hg hp (le_of_not_gt hneg)
    have hd := derivative_at_imaginary_axis hZero haxis hz h
    rw [hd] at h
    have hR : HasDerivWithinAt G 0 rightClosed z :=
      h.congr (fun w hw => ite_eq_left hw) (ite_eq_left (le_of_not_gt hneg))
    let left : Set ℂ := {w | w.re ≤ 0} ∩ strip
    have hLzero (w : ℂ) (hw : w ∈ left) : G w = 0 := by
      by_cases hn : w.re < 0
      · exact ite_eq_right (not_le.mpr hn)
      have hre : w.re = 0 := le_antisymm hw.1 (le_of_not_gt hn)
      have he : (w.im : ℂ) * I = w := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre]
      simpa only [G, ite_eq_left (le_of_not_gt hn), he] using hZero w.im hw.2
    have hL : HasDerivWithinAt G 0 left z :=
      (hasDerivWithinAt_const z left (0 : ℂ)).congr hLzero (hLzero z ⟨haxis.le, hz⟩)
    exact ((hR.union hL).mono fun w hw =>
      (le_total 0 w.re).imp id (fun h => ⟨h, hw⟩)).differentiableWithinAt
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let leftPoint : ℂ := -1 + (m : ℂ) * I
  let rightPoint : ℂ := 1 + (m : ℂ) * I
  have hLeft : leftPoint ∈ strip := by simpa [leftPoint, strip, Complex.mul_im] using hm
  have hRightS : rightPoint ∈ strip := by simpa [rightPoint, strip] using hm
  have hRightR : rightPoint ∈ rightOpen := by simp [rightPoint, rightOpen]
  have hnLeft : leftPoint ∈ {w : ℂ | w.re < 0} := by simp [leftPoint]
  have hLocZero : G =ᶠ[𝓝 leftPoint] 0 := by
    filter_upwards [(isOpen_Iio.preimage Complex.continuous_re).mem_nhds hnLeft] with w hw
    exact ite_eq_right (not_le.mpr hw)
  have hStripZero := (hDG.analyticOnNhd hsOpen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hsConvex.isPreconnected hLeft hLocZero
  have hLocF : F =ᶠ[𝓝 rightPoint] 0 := by
    filter_upwards [hsOpen.mem_nhds hRightS, hrOpen.mem_nhds hRightR] with z hs hr
    simpa only [G, ite_eq_left (le_of_lt (show 0 < z.re from hr))] using hStripZero hs
  have hOpenZero := (hDf.analyticOnNhd hrOpen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hrConvex.isPreconnected hRightR hLocF
  have hcl : closure rightOpen = rightClosed := Complex.closure_setOfPred_lt_re 0
  have hCont : ContinuousOn F rightClosed :=
    fun z hz => (areaChiralLaplace_hasDerivWithinAt hg hp hz).continuousWithinAt
  rw [← hcl] at hCont
  rw [← show rightClosed = {z : ℂ | 0 ≤ z.re} from rfl, ← hcl]
  exact hOpenZero.of_subset_closure hCont continuousOn_const subset_closure Subset.rfl

/-- A square-integrable positive radial amplitude with the indicated
integrable moments is zero when its Fourier boundary values vanish on
an open segment. The Fourier transform uses the zero extension. -/
theorem areaChiral_positive_unique {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hp : IntegrableOn (fun p : ℝ => (p : ℂ) * g p) (Ioi (0 : ℝ)))
    (h₂ : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    {a b : ℝ} (hab : a < b)
    (hZero : ∀ y ∈ Ioo a b, areaChiralLaplace g ((y : ℂ) * I) = 0) :
    g =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
  let G := (Ioi (0 : ℝ)).indicator g
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).2 hg
  have hG₂ : MemLp G 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 h₂
  have hright := areaChiralLaplace_eq_zero_of_segment hg hp hab hZero
  have hFour (y : ℝ) : 𝓕 G y = 0 := by
    have hn : 0 ≤ (((2 * Real.pi * y : ℝ) : ℂ) * I).re := by
      simp [Complex.mul_re]
    have hl : areaChiralLaplace g (((2 * Real.pi * y : ℝ) : ℂ) * I) = 0 := hright hn
    rw [Real.fourier_real_eq_integral_exp_smul]
    change (∫ p in Ioi (0 : ℝ), g p *
      Complex.exp (-(p : ℂ) * (((2 * Real.pi * y : ℝ) : ℂ) * I))) = 0 at hl
    rw [← integral_indicator measurableSet_Ioi] at hl
    convert hl using 1
    apply integral_congr_ae
    filter_upwards with p
    by_cases h : p ∈ Ioi (0 : ℝ)
    · change Complex.exp _ • ((Ioi (0 : ℝ)).indicator g p) =
        (Ioi (0 : ℝ)).indicator _ p
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, mul_comm (g p)]
      congr 2
      push_cast
      ring
    · change Complex.exp _ • ((Ioi (0 : ℝ)).indicator g p) =
        (Ioi (0 : ℝ)).indicator _ p
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  have hFourLp : (𝓕 (hG₂.toLp G) : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [line_fourier_ae_eq_L2 hG hG₂] with y hy
    rw [← hy, hFour]
    rfl
  have hGLp : hG₂.toLp G = 0 := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    rw [map_zero]
    exact hFourLp
  have hGa : G =ᵐ[volume] 0 := by
    filter_upwards [hG₂.coeFn_toLp, Lp.eq_zero_iff_ae_eq_zero.mp hGLp] with p hp hzero
    exact hp.symm.trans hzero
  filter_upwards [ae_restrict_of_ae hGa, ae_restrict_mem measurableSet_Ioi] with p hp hm
  change (Ioi (0 : ℝ)).indicator g p = 0 at hp
  rwa [Set.indicator_of_mem hm] at hp

end QG.Scalar.Laboratory
