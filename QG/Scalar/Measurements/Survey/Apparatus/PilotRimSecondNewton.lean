import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin
import Mathlib.MeasureTheory.Integral.Prod

/-! The strict second Newton moment at the centre of the actual
strength-normalized radial source, as used in Volume III's rim rank. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open ScalarModel ScalarModel.Null Canonical
open private completionMoment_integrable radialSource_continuous radialSource_weighted_integrable
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

/-- The central Newton potential of the literal product of the selected
source with its first Newton potential. -/
def secondNewtonCentre (χ : Test) (c : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (r * radialSource χ c r) * radialNewton χ c r

private theorem shellPair_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < min 1 (s/r) + min 1 (r/s) - 1 := by
  rcases le_total r s with h | h
  · rw [min_eq_left ((le_div_iff₀ hr).mpr (by simpa using h))]
    have hmin : 0 < min 1 (r/s) := lt_min zero_lt_one (div_pos hr hs)
    linarith
  · rw [min_eq_left ((le_div_iff₀ hs).mpr (by simpa using h))]
    have hmin : 0 < min 1 (s/r) := lt_min zero_lt_one (div_pos hs hr)
    linarith

/-- The second central Newton moment strictly exceeds half the square
of the first one for every shape and compact completion. All measures
are radial Lebesgue measure on positive radii. -/
theorem secondNewtonCentre_strict {χ : Test} (hχ : Completion χ) (c : ℝ) :
    0 < 2 * secondNewtonCentre χ c - (newtonCentre χ c)^2 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w (r : ℝ) := r * radialSource χ c r
  let f (p : ℝ × ℝ) := min 1 (p.2/p.1) * (w p.1 * w p.2)
  let f' (p : ℝ × ℝ) := f p.swap
  let g (p : ℝ × ℝ) := w p.1 * w p.2
  have hwC : Continuous w := continuous_id.mul (radialSource_continuous χ c)
  have hw : Integrable w μ := by
    change IntegrableOn w (Ioi (0 : ℝ))
    simpa only [w, pow_one] using (radialSource_weighted_integrable hχ c 1).integrableOn
  have hg : Integrable g (μ.prod μ) := hw.mul_prod hw
  have hrad : ∀ᵐ r ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have hpair : ∀ᵐ p ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
      (hrad.mono fun _ hr => hrad.mono fun _ hs => ⟨hr,hs⟩)
  have hw0 {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w r :=
    mul_nonneg hr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfM : Measurable f := by
    dsimp [f]
    fun_prop
  have hf : Integrable f (μ.prod μ) := hg.mono' hfM.aestronglyMeasurable (by
    filter_upwards [hpair] with p hp
    have hk : 0 ≤ min 1 (p.2 / p.1) := le_min zero_le_one (div_nonneg hp.2.le hp.1.le)
    have hz := mul_nonneg (hw0 hp.1.le) (hw0 hp.2.le)
    rw [Real.norm_of_nonneg (mul_nonneg hk hz)]
    exact mul_le_of_le_one_left hz (min_le_left _ _))
  have hf' : Integrable f' (μ.prod μ) := hf.swap
  have hE : (∫ p, f p ∂μ.prod μ) = secondNewtonCentre χ c := by
    rw [integral_prod f hf]
    apply integral_congr_ae
    filter_upwards [hrad] with r hr
    unfold radialNewton
    rw [ite_eq_right hr.ne', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with s
    dsimp only [f]
    ring
  have hE' : (∫ p, f' p ∂μ.prod μ) = secondNewtonCentre χ c := by
    change (∫ p : ℝ × ℝ, f p.swap ∂μ.prod μ) = _
    rw [integral_prod_swap, hE]
  have hgA : (∫ p, g p ∂μ.prod μ) = (newtonCentre χ c)^2 := by
    rw [integral_prod_mul, pow_two]
    rfl
  let d := f + f' - g
  have hd : Integrable d (μ.prod μ) := (hf.add hf').sub hg
  have hdEq (p : ℝ × ℝ) : d p =
      (min 1 (p.2/p.1) + min 1 (p.1/p.2) - 1) * (w p.1 * w p.2) := by
    dsimp [d, f, f', g]
    ring
  have hd0 : 0 ≤ᵐ[μ.prod μ] d := by
    filter_upwards [hpair] with p hp
    rw [hdEq]
    exact mul_nonneg (shellPair_pos hp.1 hp.2).le (mul_nonneg (hw0 hp.1.le) (hw0 hp.2.le))
  have hzero : radialSource χ c 0 = 1 := by
    obtain ⟨R,hR,hCore⟩ := completionProfile_core hχ
    have he := hCore 0 ⟨neg_lt_zero.mpr hR,hR⟩
    simp [radialSource, he]
  obtain ⟨r,hr,hrCore⟩ := Metric.eventually_nhds_iff.mp
    ((radialSource_continuous χ c).continuousAt.eventually (lt_mem_nhds (
      show 0 < radialSource χ c 0 by rw [hzero]; norm_num)))
  have hrect : Ioo (0 : ℝ) r ×ˢ Ioo (0 : ℝ) r ⊆ Function.support d := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hu' : 0 < w u := mul_pos hu.1 (hrCore (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2))
    have hv' : 0 < w v := mul_pos hv.1 (hrCore (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]
      exact hv.2))
    exact ne_of_gt (by rw [hdEq]; exact mul_pos (shellPair_pos hu.1 hv.1) (mul_pos hu' hv'))
  have hμI : μ (Ioo 0 r) = ENNReal.ofReal r := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (fun _ h => h.1),
      Real.volume_Ioo, sub_zero]
  have hpos : 0 < ∫ p, d p ∂μ.prod μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hd0 hd]
    apply lt_of_lt_of_le _ (measure_mono hrect)
    rw [Measure.prod_prod, hμI]
    rw [← ENNReal.ofReal_mul hr.le, ENNReal.ofReal_pos]
    exact mul_pos hr hr
  change 0 < ∫ p, ((f + f') - g) p ∂μ.prod μ at hpos
  rw [integral_sub' (hf.add hf') hg, integral_add' hf hf', hE, hE', hgA] at hpos
  linarith

/-- The second radial Newton potential on positive radii, with its
original central value. -/
def secondRadialNewton (χ : Test) (c r : ℝ) : ℝ :=
  if r = 0 then secondNewtonCentre χ c else
    ∫ s in Ioi (0 : ℝ), min 1 (s / r) * ((s * radialSource χ c s) * radialNewton χ c s)

private theorem radialKernel_integrable {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    IntegrableOn (fun r => min 1 (r/b) * g r) (Ioi (0 : ℝ)) := by
  apply hg.norm.mono'
  · exact ((continuous_const.min (continuous_id.div_const b)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    rw [norm_mul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (le_of_lt (show 0 < r from hr)) hb.le))]
    exact mul_le_of_le_one_left (norm_nonneg (g r)) (min_le_left (1 : ℝ) (r / b))

private theorem radialNewton_nonneg_le {χ : Test} (hχ : Completion χ) (c : ℝ)
    {b : ℝ} (hb : 0 < b) :
    0 ≤ radialNewton χ c b ∧ radialNewton χ c b ≤ newtonCentre χ c := by
  let g (r : ℝ) := r * radialSource χ c r
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    simpa only [g, pow_one] using (radialSource_weighted_integrable hχ c 1).integrableOn
  have hp : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r :=
    ae_restrict_mem measurableSet_Ioi
  rw [radialNewton, ite_eq_right hb.ne']
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hp] with r hr
    exact mul_nonneg (le_min zero_le_one (div_nonneg (le_of_lt (show 0 < r from hr)) hb.le))
      (mul_nonneg hr.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · change (∫ r in Ioi (0 : ℝ), min 1 (r/b) * g r) ≤ ∫ r in Ioi (0 : ℝ), g r
    apply integral_mono_ae (radialKernel_integrable hb hg) hg
    filter_upwards [hp] with r hr
    exact mul_le_of_le_one_left (mul_nonneg hr.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (min_le_left _ _)

private theorem secondSource_integrable {χ : Test} (hχ : Completion χ) (c : ℝ) :
    IntegrableOn (fun r => (r * radialSource χ c r) * radialNewton χ c r) (Ioi (0 : ℝ)) := by
  let g (r : ℝ) := r * radialSource χ c r
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    simpa only [g, pow_one] using (radialSource_weighted_integrable hχ c 1).integrableOn
  have hC : ContinuousOn (radialNewton χ c) (Ioi (0 : ℝ)) :=
    fun r hr => ((radialNewton_hasDerivAt hχ c hr).continuousAt.continuousWithinAt)
  apply (hg.mul_const (newtonCentre χ c)).mono'
  · exact hg.aestronglyMeasurable.mul (hC.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    obtain ⟨hn,hA⟩ := radialNewton_nonneg_le hχ c hr
    change ‖g r * radialNewton χ c r‖ ≤ g r * newtonCentre χ c
    have hg0 : 0 ≤ g r := mul_nonneg (le_of_lt (show 0 < r from hr))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg hg0 hn)]
    exact mul_le_mul_of_nonneg_left hA hg0

private theorem radialKernel_sub_centre {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    (∫ r in Ioi (0 : ℝ), min 1 (r/b) * g r) - (∫ r in Ioi (0 : ℝ), g r) =
      ∫ r in (0 : ℝ)..b, (r/b - 1) * g r := by
  let v (r : ℝ) := min 1 (r/b) * g r - g r
  have hv : IntegrableOn v (Ioi (0 : ℝ)) := (radialKernel_integrable hb hg).sub hg
  have hDis : Disjoint (Ioc (0 : ℝ) b) (Ioi b) :=
    disjoint_left.mpr (fun _ hi ho => ho.not_ge hi.2)
  rw [← integral_sub (radialKernel_integrable hb hg) hg]
  change (∫ r in Ioi (0 : ℝ), v r) = _
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union hDis measurableSet_Ioi
    (hv.mono_set fun _ hr => hr.1) (hv.mono_set fun _ hr => hb.trans hr),
    intervalIntegral.integral_of_le hb.le]
  have hOut : (∫ r in Ioi b, v r) = 0 := by
    rw [← integral_zero (μ := volume.restrict (Ioi b)) (G := ℝ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change min 1 (r/b) * g r - g r = 0
    rw [min_eq_left ((le_div_iff₀ hb).mpr (by simpa using (le_of_lt (show b < r from hr)))),
      one_mul, sub_self]
  rw [hOut, add_zero]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change min 1 (r/b) * g r - g r = (r/b - 1) * g r
  rw [min_eq_right ((div_le_iff₀ hb).mpr (by simpa using hr.2))]
  ring

/-- Replacing only the strictly interior shells gives the exact second
Newton potential on the original smooth core. -/
theorem secondRadialNewton_core_integral {χ : Test} (hχ : Completion χ)
    (c : ℝ) {b : ℝ} (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    secondRadialNewton χ c b - secondNewtonCentre χ c =
      ∫ r in (0 : ℝ)..b, (r/b - 1) * r * (1-c*r^2)^2 *
        (newtonCentre χ c - r^2/6 + c*r^4/10 - c^2*r^6/42) := by
  rw [secondRadialNewton, ite_eq_right hb.ne', secondNewtonCentre,
    radialKernel_sub_centre hb (secondSource_integrable hχ c)]
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hCoreR : ∀ s ∈ Icc 0 r, completionProfile χ s = 1 :=
    fun s hs => hCore s ⟨hs.1,hs.2.trans hr.2⟩
  dsimp only
  rw [radialNewton_core hχ c hr.1 hCoreR, radialSource, hCore r ⟨hr.1.le,hr.2⟩]
  ring

private def secondSourceCoeff (a c : ℝ) : Fin 6 → ℝ :=
  ![a, -2*c*a - 1/6, c^2*a + 13*c/30, -41*c^2/105, 31*c^3/210, -c^4/42]

private theorem secondSourceCoeff_sum (a c r : ℝ) :
    ∑ j : Fin 6, secondSourceCoeff a c j * r^(2*(j : ℕ)) =
      (1-c*r^2)^2 * (a-r^2/6+c*r^4/10-c^2*r^6/42) := by
  simp [Fin.sum_univ_succ, secondSourceCoeff]
  ring

private theorem integral_shellMonomial {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ r in (0 : ℝ)..b, (r/b-1) * r * r^n) =
      -b^(n+2) / ((n+2 : ℝ)*(n+3)) := by
  have he (r : ℝ) : (r/b-1)*r*r^n = r^(n+2)/b - r^(n+1) := by
    rw [pow_succ r (n+1), pow_succ r n]
    ring
  simp_rw [he]
  have h₁ : IntervalIntegrable (fun r : ℝ => r^(n+2)/b) volume 0 b :=
    ((continuous_id.pow (n+2)).div_const b).intervalIntegrable 0 b
  have h₂ : IntervalIntegrable (fun r : ℝ => r^(n+1)) volume 0 b :=
    (continuous_id.pow (n+1)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_div, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_ofNat]
  rw [show n+2+1 = (n+2)+1 by rfl, pow_succ b (n+2),
    show n+1+1 = n+2 by omega]
  have hb' : b ≠ 0 := hb.ne'
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 2 + 1 ≠ 0 := by positivity
  have h4 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hb', h2, h3, h4]
  ring

/-- The exact finite even polynomial for the second Newton potential
on the core, through degree twelve, with the original central value. -/
theorem secondRadialNewton_core_polynomial {χ : Test} (hχ : Completion χ) (c : ℝ)
    {b : ℝ} (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    secondRadialNewton χ c b = secondNewtonCentre χ c -
      ∑ j : Fin 6, secondSourceCoeff (newtonCentre χ c) c j *
        (b^(2*(j : ℕ)+2) / (((2*(j : ℕ)+2 : ℕ) : ℝ) * ((2*(j : ℕ)+3 : ℕ) : ℝ))) := by
  have hCoreEq := secondRadialNewton_core_integral hχ c hb hCore
  let a := newtonCentre χ c
  have hSum (r : ℝ) : (r/b-1) * r * (1-c*r^2)^2 *
        (a-r^2/6+c*r^4/10-c^2*r^6/42) =
      ∑ j : Fin 6, secondSourceCoeff a c j * ((r/b-1)*r*r^(2*(j : ℕ))) := by
    rw [mul_assoc ((r/b-1)*r), ← secondSourceCoeff_sum a c r, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [show (fun r : ℝ => (r/b-1) * r * (1-c*r^2)^2 *
        (a-r^2/6+c*r^4/10-c^2*r^6/42)) = fun r =>
      ∑ j : Fin 6, secondSourceCoeff a c j * ((r/b-1)*r*r^(2*(j : ℕ))) from
        funext hSum] at hCoreEq
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (show Continuous (fun r : ℝ => secondSourceCoeff a c j *
      ((r/b-1)*r*r^(2*(j : ℕ)))) by fun_prop).intervalIntegrable 0 b)] at hCoreEq
  simp only [intervalIntegral.integral_const_mul, integral_shellMonomial hb, neg_div,
    mul_neg, Finset.sum_neg_distrib] at hCoreEq
  push_cast at hCoreEq ⊢
  linarith only [hCoreEq]

private def sourceShapeTerm (χ : Test) (i : Fin 3) (r : ℝ) : ℝ :=
  (![1, -2, 1] : Fin 3 → ℝ) i * (r^(2*(i : ℕ)+1) * completionProfile χ r ^ 2)

private theorem sourceShapeTerm_integrable {χ : Test} (hχ : Completion χ) (i : Fin 3) :
    IntegrableOn (sourceShapeTerm χ i) (Ioi (0 : ℝ)) :=
  ((completionMoment_integrable hχ (2*(i : ℕ)+1)).const_mul
    ((![1, -2, 1] : Fin 3 → ℝ) i)).integrableOn

private theorem sourceShapeTerm_sum (χ : Test) (c r : ℝ) :
    r * radialSource χ c r = ∑ i : Fin 3, c^(i : ℕ) * sourceShapeTerm χ i r := by
  simp [Fin.sum_univ_succ, sourceShapeTerm, radialSource]
  ring

private theorem shell_integrable_pair {u v : ℝ → ℝ}
    (hu : IntegrableOn u (Ioi (0 : ℝ))) (hv : IntegrableOn v (Ioi (0 : ℝ))) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    Integrable (fun p : ℝ × ℝ => min 1 (p.2/p.1) * (u p.1 * v p.2)) (μ.prod μ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  change Integrable u μ at hu
  change Integrable v μ at hv
  change Integrable _ (μ.prod μ)
  have huv := hu.mul_prod hv
  have hk : Measurable (fun p : ℝ × ℝ => min (1 : ℝ) (p.2/p.1)) := by fun_prop
  apply huv.norm.mono' (hk.aestronglyMeasurable.mul huv.aestronglyMeasurable)
  have hrad : ∀ᵐ r ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have hpair : ∀ᵐ p ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
      (hrad.mono fun _ hr => hrad.mono fun _ hs => ⟨hr,hs⟩)
  filter_upwards [hpair] with p hp
  change ‖min 1 (p.2/p.1) * (u p.1 * v p.2)‖ ≤ ‖u p.1 * v p.2‖
  rw [norm_mul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hp.2.le hp.1.le))]
  exact mul_le_of_le_one_left (norm_nonneg (u p.1 * v p.2)) (min_le_left _ _)

private theorem secondNewtonCentre_integral_pair {χ : Test} (hχ : Completion χ) (c : ℝ) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let w := fun r => r * radialSource χ c r
    secondNewtonCentre χ c = ∫ p : ℝ × ℝ, min 1 (p.2/p.1) * (w p.1 * w p.2) ∂μ.prod μ := by
  intro μ w
  have hw : IntegrableOn w (Ioi (0 : ℝ)) := by
    simpa only [w, pow_one] using (radialSource_weighted_integrable hχ c 1).integrableOn
  rw [integral_prod _ (shell_integrable_pair hw hw)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  change w r * radialNewton χ c r = ∫ s, min 1 (s/r) * (w r * w s) ∂μ
  rw [radialNewton, ite_eq_right (show 0 < r from hr).ne', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  ring

/-- The actual central second Newton moment is a smooth quartic in
shape, through the two radial shell weights in the original kernel. -/
theorem secondNewtonCentre_contDiff {χ : Test} (hχ : Completion χ) :
    ContDiff ℝ ∞ (secondNewtonCentre χ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K (i j : Fin 3) (p : ℝ × ℝ) :=
    min 1 (p.2/p.1) * (sourceShapeTerm χ i p.1 * sourceShapeTerm χ j p.2)
  have hK (i j : Fin 3) : Integrable (K i j) (μ.prod μ) :=
    shell_integrable_pair (sourceShapeTerm_integrable hχ i) (sourceShapeTerm_integrable hχ j)
  let P (c : ℝ) :=
    ∑ i : Fin 3, ∑ j : Fin 3, (c^(i : ℕ) * c^(j : ℕ)) * (∫ p, K i j p ∂μ.prod μ)
  have hP : ContDiff ℝ ∞ P := by
    unfold P
    fun_prop
  convert hP using 1
  funext c
  rw [secondNewtonCentre_integral_pair hχ c]
  let F (i j : Fin 3) (p : ℝ × ℝ) := (c^(i : ℕ) * c^(j : ℕ)) * K i j p
  have hF (i j : Fin 3) : Integrable (F i j) (μ.prod μ) :=
    (hK i j).const_mul _
  calc
    (∫ p : ℝ × ℝ, min 1 (p.2/p.1) *
        ((p.1 * radialSource χ c p.1) * (p.2 * radialSource χ c p.2)) ∂μ.prod μ)
        = ∫ p, ∑ i : Fin 3, ∑ j : Fin 3, F i j p ∂μ.prod μ := by
          apply integral_congr_ae
          filter_upwards [] with p
          rw [sourceShapeTerm_sum χ c p.1, sourceShapeTerm_sum χ c p.2, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [F,K]
          ring
    _ = P c := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hF i j)]
      simp only [F, integral_const_mul]

private def secondRimRest (χ : Test) (c b : ℝ) : ℝ :=
  -∑ i : Fin 5, secondSourceCoeff (newtonCentre χ c) c i.succ *
    (b^(2*(i : ℕ)) / (((2*(i.succ : ℕ)+2 : ℕ) : ℝ) * ((2*(i.succ : ℕ)+3 : ℕ) : ℝ)))

private def secondRimRestShape (χ : Test) (c b : ℝ) : ℝ :=
  -∑ i : Fin 5, deriv (fun sh => secondSourceCoeff (newtonCentre χ sh) sh i.succ) c *
    (b^(2*(i : ℕ)) / (((2*(i.succ : ℕ)+2 : ℕ) : ℝ) * ((2*(i.succ : ℕ)+3 : ℕ) : ℝ)))

private theorem secondRadialNewton_core_split {χ : Test} (hχ : Completion χ) (c : ℝ)
    {b : ℝ} (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    secondRadialNewton χ c b =
      secondNewtonCentre χ c - newtonCentre χ c * b^2/6 + b^4 * secondRimRest χ c b := by
  rw [secondRadialNewton_core_polynomial hχ c hb hCore, Fin.sum_univ_succ, secondRimRest,
    mul_neg, Finset.mul_sum]
  have hSum : (∑ i : Fin 5, secondSourceCoeff (newtonCentre χ c) c i.succ *
      (b^(2*(i.succ : ℕ)+2) / (((2*(i.succ : ℕ)+2 : ℕ) : ℝ) * ((2*(i.succ : ℕ)+3 : ℕ) : ℝ)))) =
      ∑ i : Fin 5, b^4 * (secondSourceCoeff (newtonCentre χ c) c i.succ *
        (b^(2*(i : ℕ)) / (((2*(i.succ : ℕ)+2 : ℕ) : ℝ) * ((2*(i.succ : ℕ)+3 : ℕ) : ℝ)))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*(i.succ : ℕ)+2 = 4 + 2*(i : ℕ) by simp only [Fin.val_succ]; omega, pow_add]
    ring
  rw [hSum]
  norm_num [secondSourceCoeff]
  ring

private theorem secondSourceCoeff_contDiff {χ : Test} (hχ : Completion χ) (i : Fin 6) :
    ContDiff ℝ ∞ (fun sh => secondSourceCoeff (newtonCentre χ sh) sh i) := by
  have hA : ContDiff ℝ ∞ (newtonCentre χ) := by
    rw [show newtonCentre χ = _ from funext (newtonCentre_moments hχ)]
    fun_prop
  fin_cases i
  · exact hA
  · change ContDiff ℝ ∞ (fun sh : ℝ => -2*sh*newtonCentre χ sh - 1/6)
    fun_prop
  · change ContDiff ℝ ∞ (fun sh : ℝ => sh^2*newtonCentre χ sh + 13*sh/30)
    fun_prop
  · change ContDiff ℝ ∞ (fun sh : ℝ => -41*sh^2/105)
    fun_prop
  · change ContDiff ℝ ∞ (fun sh : ℝ => 31*sh^3/210)
    fun_prop
  · change ContDiff ℝ ∞ (fun sh : ℝ => -sh^4/42)
    fun_prop

private theorem secondRimRest_hasDerivAt {χ : Test} (hχ : Completion χ) (c b : ℝ) :
    HasDerivAt (fun sh => secondRimRest χ sh b) (secondRimRestShape χ c b) c := by
  unfold secondRimRest secondRimRestShape
  exact (HasDerivAt.fun_sum (fun i _ =>
    (((secondSourceCoeff_contDiff hχ i.succ).differentiable (by simp) c).hasDerivAt).mul_const _)).neg

private theorem secondRadialNewton_shape_core {χ : Test} (hχ : Completion χ) (c : ℝ)
    {b : ℝ} (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    HasDerivAt (fun sh => secondRadialNewton χ sh b)
      (deriv (secondNewtonCentre χ) c - newtonCentreShape χ c * b^2/6 +
        b^4 * secondRimRestShape χ c b) c := by
  have hA := newtonCentre_hasDerivAt hχ c
  have hB := ((secondNewtonCentre_contDiff hχ).differentiable (by simp) c).hasDerivAt
  exact ((hB.sub ((hA.mul_const (b^2)).div_const 6)).add
    ((secondRimRest_hasDerivAt hχ c b).const_mul (b^4))).congr_of_eventuallyEq
      (Eventually.of_forall fun sh => secondRadialNewton_core_split hχ sh hb hCore)

open PilotGrazingSelectedRimJet (rimNewtonValue rimNewtonRadial)

/-- The leading coefficient of the strength/shape determinant in
Volume III's first rim rank, built from both literal Newton potentials. -/
def rimStrengthShapeCoefficient (χ : Test) (c b : ℝ) : ℝ :=
  radialNewton χ c b * deriv (fun sh => secondRadialNewton χ sh b) c -
    2 * secondRadialNewton χ c b * deriv (fun sh => radialNewton χ sh b) c

/-- The literal determinant coefficient is nonzero at every sufficiently
small positive radius, even when the two central shape readings have
zero determinant. The cubic completion moment fixes the sign of the
first central shape derivative uniformly in the given shape range. -/
theorem rimStrengthShapeCoefficient_eventually_ne_zero {χ : Test} (hχ : Completion χ)
    {s c : ℝ} (hc : c ≤ s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), rimStrengthShapeCoefficient χ c b ≠ 0 := by
  let a := newtonCentre χ c
  let ac := newtonCentreShape χ c
  let e := secondNewtonCentre χ c
  let ec := deriv (secondNewtonCentre χ) c
  let d₀ := a*ec - 2*e*ac
  let d₂ := (a*ac-ec)/6
  let a₂ (b : ℝ) := -1/6 + c*b^2/10 - c^2*b^4/42
  let ac₄ (b : ℝ) := 1/10 - 2*c*b^2/42
  let eb₄ (b : ℝ) := secondRimRest χ c b
  let ec₄ (b : ℝ) := secondRimRestShape χ c b
  let R (b : ℝ) := (c/10 - c^2*b^2/42)*ec - a₂ b * ac / 6 +
      (a + b^2*a₂ b)*ec₄ b - 2 * ((e-a*b^2/6+b^4*eb₄ b)*ac₄ b + ac*eb₄ b)
  have hR : Continuous R := by
    unfold R a₂ ac₄ eb₄ ec₄ secondRimRest secondRimRestShape
    fun_prop
  obtain ⟨r,hr,hCore⟩ := completionProfile_core hχ
  have hbI : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioo 0 r := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with b hp hlt
    exact ⟨hp,hlt⟩
  have hFormula : (fun b => rimStrengthShapeCoefficient χ c b) =ᶠ[𝓝[>] 0]
      (fun b => d₀ + b^2*d₂ + b^4*R b) := by
    filter_upwards [hbI] with b hb
    have hCoreB : ∀ z ∈ Icc 0 b, completionProfile χ z = 1 := by
      intro z hz
      exact hCore z ⟨(neg_lt_zero.mpr hr).trans_le hz.1, hz.2.trans_lt hb.2⟩
    have hAc := (radialNewton_core_jet hχ hb hCore c).2.1.deriv
    rw [rimStrengthShapeCoefficient, hAc, radialNewton_core hχ c hb.1 hCoreB,
      secondRadialNewton_core_split hχ c hb.1 hCoreB,
      (secondRadialNewton_shape_core hχ c hb.1 hCoreB).deriv]
    dsimp only [rimNewtonValue, a, ac, e, ec, d₀, d₂, R, a₂, ac₄, eb₄, ec₄]
    ring
  by_cases h0 : d₀ = 0
  · have h2 : d₂ ≠ 0 := by
      intro h2
      have heq : ec = a*ac := by dsimp only [d₂] at h2; linarith
      have hProd : (a^2-2*e)*ac = 0 := by
        calc
          _ = a*ec - 2*e*ac := by rw [heq]; ring
          _ = 0 := h0
      have hStrict := secondNewtonCentre_strict hχ c
      have hDiff : a^2-2*e ≠ 0 := by dsimp only [a,e]; linarith
      have hShape : ac < 0 :=
        (newtonCentreShape_le hχ hc hSmall).trans_lt (neg_lt_zero.mpr (completionMoment_pos hχ 3))
      exact (mul_ne_zero hDiff hShape.ne) hProd
    have hNZ : ∀ᶠ b in 𝓝[>] (0 : ℝ), d₂ + b^2*R b ≠ 0 := by
      have hC : Continuous (fun b : ℝ => d₂ + b^2*R b) :=
        continuous_const.add ((continuous_id.pow 2).mul hR)
      have hh : (fun b : ℝ => d₂ + b^2*R b) 0 ≠ 0 := by simpa using h2
      exact (hC.continuousAt.eventually_ne hh).filter_mono nhdsWithin_le_nhds
    filter_upwards [hFormula,hNZ,hbI] with b he hNe hb
    rw [he,h0,zero_add,show b^2*d₂+b^4*R b = b^2*(d₂+b^2*R b) by ring]
    exact mul_ne_zero (pow_ne_zero _ hb.1.ne') hNe
  · have hC : Continuous (fun b : ℝ => d₀ + b^2*d₂ + b^4*R b) :=
      (continuous_const.add ((continuous_id.pow 2).mul continuous_const)).add
        ((continuous_id.pow 4).mul hR)
    have hh : (fun b : ℝ => d₀ + b^2*d₂ + b^4*R b) 0 ≠ 0 := by simpa using h0
    filter_upwards [hFormula,(hC.continuousAt.eventually_ne hh).filter_mono nhdsWithin_le_nhds] with b he hn
    exact he ▸ hn

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
