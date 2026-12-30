import QG.ScalarModel.NullProfiles
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Positivity of the cone focus and uniform thin-layer comparison of the two costs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null

private theorem band_order (I : Band) : 0 < I.A ∧ I.A < I.B := by
  unfold Band.A Band.B
  constructor <;> linarith [I.inside.1, I.inside.2]

private theorem zero_of_outside_support {g : ℝ → ℝ} {U : Set ℝ}
    (hs : tsupport g ⊆ U) {x : ℝ} (hx : x ∉ U) : g x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))

private theorem quotient_deriv_zero_below {a b : ℝ} {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Ioo a b) {x : ℝ} (hx : x ≤ a) :
    deriv (fun y => g y / y) x = 0 := by
  have he : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
    (fun h => hx.not_gt (hs h).1)
  have hq : (fun y => g y / y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [he] with y hy
    change g y = 0 at hy
    simp only [hy, zero_div]
  rw [hq.deriv_eq, deriv_const]

private theorem integral_trim_left {a l b : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ l) (hl : l ≤ b) (hz : ∀ x ≤ l, f x = 0) :
    (∫ x in a..b, f x) = ∫ x in l..b, f x := by
  rw [intervalIntegral.integral_of_le (ha.trans hl), intervalIntegral.integral_of_le hl]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (fun _ hx => ⟨ha.trans_lt hx.1, hx.2⟩)
  exact fun x hx => hz x (le_of_not_gt (fun h => hx.2 ⟨h, hx.1.2⟩))

private def focusDensity (b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * (b - x) * x * (deriv (fun y => g y / y) x)^2

private def modularDensity (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x - a) * (b - x) / (b - a) * (deriv g x)^2

private theorem quotient_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => g y / y) ((deriv g x * x - g x) / x^2) x := by
  have h := ((hg.differentiable (by norm_num) x).hasDerivAt).div (hasDerivAt_id' x) hx
  change HasDerivAt (fun y => g y / y) _ x at h
  simpa only [id_eq, mul_one] using h

private theorem focusDensity_continuousOn {a b : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) : ContinuousOn (focusDensity b g) (Icc a b) := by
  have hI : ContinuousOn (fun x => (deriv g x * x - g x) / x^2) (Icc a b) :=
    (((hg.continuous_deriv (by norm_num)).mul continuous_id).sub hg.continuous).continuousOn.div
      (continuous_id.pow 2).continuousOn (fun x hx => pow_ne_zero _ (ha.trans_le hx.1).ne')
  have hW : Continuous (fun x : ℝ => b * (b - x) * x) := by fun_prop
  apply (hW.continuousOn.mul (hI.pow 2)).congr
  intro x hx
  rw [focusDensity, (quotient_deriv hg (ha.trans_le hx.1).ne').deriv]
  rfl

private theorem focusDensity_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (g : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ focusDensity b g x :=
  mul_nonneg (mul_nonneg (mul_nonneg (ha.trans hab) (sub_nonneg.mpr hx.2))
    (ha.trans hx.1)) (sq_nonneg _)

private theorem focus_term_trim {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hs : tsupport g ⊆ Ioo a b) :
    (∫ x in 0..b, focusDensity b g x) = ∫ x in a..b, focusDensity b g x := by
  apply integral_trim_left ha hab
  intro x hx
  rw [focusDensity, quotient_deriv_zero_below hs hx, zero_pow (by decide), mul_zero]

private theorem focus_term_by_parts {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hga : g a = 0) :
    (∫ x in a..b, focusDensity b g x) =
      (∫ x in a..b, b * (b - x) / x * (deriv g x)^2) -
        ∫ x in a..b, b^2 / x^3 * (g x)^2 := by
  let w (x : ℝ) := b * (b - x) / x^2
  let w' (x : ℝ) := b / x^2 - 2*b^2 / x^3
  let D (x : ℝ) := w' x * (g x)^2 + w x * (2 * g x * deriv g x)
  have hwp (x : ℝ) (hx : 0 < x) : HasDerivAt w (w' x) x := by
    have h := (((hasDerivAt_const x b).sub (hasDerivAt_id' x)).const_mul b).div
      ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx.ne')
    apply h.congr_deriv
    simp only [w', Pi.pow_apply, Pi.sub_apply]
    norm_num
    field_simp [hx.ne']
    ring
  have hD (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun t => w t * (g t)^2) (D x) x := by
    have h := (hwp x (ha.trans_le hx.1)).mul (((hg.differentiable (by norm_num) x).hasDerivAt).pow 2)
    apply h.congr_deriv
    simp only [D, Pi.pow_apply]
    ring
  have hpow (n : ℕ) : ∀ x ∈ Icc a b, x^n ≠ 0 :=
    fun x hx => pow_ne_zero _ (ha.trans_le hx.1).ne'
  have hw : ContinuousOn w (Icc a b) := by
    have h : Continuous (fun x : ℝ => b * (b - x)) := by fun_prop
    exact h.continuousOn.div (continuous_id.pow 2).continuousOn (hpow 2)
  have hw' : ContinuousOn w' (Icc a b) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn (hpow 2)).sub
      (continuousOn_const.div (continuous_id.pow 3).continuousOn (hpow 3))
  have hgd := hg.continuous_deriv (by norm_num)
  have hg2 := (hg.continuous.pow 2).continuousOn (s := Icc a b)
  have hcross : Continuous (fun x => 2 * g x * deriv g x) := (continuous_const.mul hg.continuous).mul hgd
  have hDc : ContinuousOn D (Icc a b) := (hw'.mul hg2).add (hw.mul hcross.continuousOn)
  have hDz : (∫ x in a..b, D x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hD x (by rwa [uIcc_of_le hab] at hx)) (hDc.intervalIntegrable_of_Icc hab)]
    simp [w, hga]
  let P (x : ℝ) := b * (b - x) / x * (deriv g x)^2
  let Q (x : ℝ) := b^2 / x^3 * (g x)^2
  have hP : ContinuousOn P (Icc a b) := by
    have h : Continuous (fun x : ℝ => b * (b - x)) := by fun_prop
    exact (h.continuousOn.div continuous_id.continuousOn (fun x hx => (ha.trans_le hx.1).ne')).mul
      (hgd.pow 2).continuousOn
  have hQ : ContinuousOn Q (Icc a b) :=
    (continuousOn_const.div (continuous_id.pow 3).continuousOn (hpow 3)).mul hg2
  have hpoint (x : ℝ) (hx : x ∈ uIcc a b) : focusDensity b g x = P x - Q x - D x := by
    rw [uIcc_of_le hab] at hx
    have hxp := ha.trans_le hx.1
    rw [focusDensity, (quotient_deriv hg hxp.ne').deriv]
    dsimp only [P, Q, D, w, w']
    field_simp [hxp.ne']
    ring
  have hPQ : IntervalIntegrable (fun x => P x - Q x) volume a b :=
    (hP.sub hQ).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_sub
    hPQ (hDc.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_sub (hP.intervalIntegrable_of_Icc hab) (hQ.intervalIntegrable_of_Icc hab),
    hDz, sub_zero]

private theorem deriv_sq_integrable {Y : Profile} {U : Set ℝ}
    (hY : smoothList Y U) (j : ModeIndex) : Integrable (fun x => (deriv (Y j) x)^2) := by
  obtain ⟨K, hK, _, hKs⟩ := hY.1
  have hs : HasCompactSupport (deriv (Y j)) :=
    hK.of_isClosed_subset isClosed_closure (tsupport_deriv_subset.trans (hKs j))
  exact ((hY.2.1 j 2).continuous_deriv (by norm_num)).pow 2 |>.integrable_of_hasCompactSupport
    (by simpa only [pow_two] using hs.mul_right (f' := deriv (Y j)))

private theorem deriv_sq_summable {Y : Profile} {U : Set ℝ} (hY : smoothList Y U) :
    Summable (fun j => ∫ x, (deriv (Y j) x)^2) := by
  have hm : (∑' j, ∫⁻ x, ENNReal.ofReal ((deriv (Y j) x)^2)) < ⊤ := by
    simpa only [pow_zero, one_mul, iteratedDeriv_one] using hY.2.2 1 0
  apply (ENNReal.summable_toReal hm.ne).congr
  intro j
  rw [← ofReal_integral_eq_lintegral_ofReal (deriv_sq_integrable hY j)
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem focus_term_summable {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    Summable (fun j => ∫ x in 0..I.B, focusDensity I.B (Y j) x) := by
  have ⟨hA, hAB⟩ := band_order I
  have hB := hA.trans hAB
  have hs (j : ModeIndex) : tsupport (Y j) ⊆ Ioo I.A I.B := by
    obtain ⟨_, _, hKU, hKs⟩ := hY.1
    exact (hKs j).trans hKU
  let C := I.B * (I.B-I.A) / I.A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) ((deriv_sq_summable hY).mul_left C)
  · exact intervalIntegral.integral_nonneg (hB.le)
      (focusDensity_nonneg le_rfl hB.le (Y j))
  · let g := Y j
    have hg := hY.2.1 j 2
    rw [focus_term_trim hA.le hAB.le (hs j),
      focus_term_by_parts hA hAB.le hg (zero_of_outside_support (hs j) (by simp))]
    have hQ : 0 ≤ ∫ x in I.A..I.B, I.B^2 / x^3 * (g x)^2 := by
      apply intervalIntegral.integral_nonneg hAB.le
      intro x hx
      have hx' := hA.trans_le hx.1
      positivity
    have hW : ContinuousOn (fun x : ℝ => I.B * (I.B-x) / x) (Icc I.A I.B) := by
      have h : Continuous (fun x : ℝ => I.B * (I.B - x)) := by fun_prop
      exact h.continuousOn.div continuous_id.continuousOn (fun x hx => (hA.trans_le hx.1).ne')
    have hD := (hg.continuous_deriv (by norm_num)).pow 2
    have he : (∫ x in I.A..I.B, I.B * (I.B-x) / x * (deriv g x)^2) ≤
        ∫ x in I.A..I.B, C * (deriv g x)^2 := by
      apply intervalIntegral.integral_mono_on hAB.le
        ((hW.mul hD.continuousOn).intervalIntegrable_of_Icc hAB.le)
        ((continuous_const.mul hD).intervalIntegrable _ _)
      intro x hx
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [C]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 _) hB.le)
        (hA.trans_le hx.1).le |>.trans
        (div_le_div_of_nonneg_left (mul_nonneg hB.le (sub_nonneg.mpr hAB.le)) hA hx.1)
    refine (sub_le_self _ hQ).trans (he.trans ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hAB.le]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (deriv_sq_integrable hY j) (ae_of_all _ fun _ => sq_nonneg _)) hC

/-- The cone focus is strictly positive for every nonzero smooth profile on
its certified band, with summability over all angular modes. -/
theorem focus_pos {I : Band} {Y : Profile} (hY : smoothList Y I.range) (hne : Y ≠ 0) :
    0 < focus I Y := by
  classical
  have ⟨hA, hAB⟩ := band_order I
  have hB := hA.trans hAB
  obtain ⟨j, x, hx⟩ : ∃ j x, Y j x ≠ 0 := by
    by_contra! h
    exact hne (funext fun j => funext (h j))
  obtain ⟨K, _, hKI, hKs⟩ := hY.1
  have hs : tsupport (Y j) ⊆ Ioo I.A I.B := (hKs j).trans hKI
  have hxI := hs (subset_tsupport (Y j) hx)
  let g := Y j
  let q := fun t => g t / t
  have hg := hY.2.1 j 2
  have hq : ContinuousOn q (Icc I.A x) :=
    hg.continuous.continuousOn.div continuous_id.continuousOn (fun t ht => (hA.trans_le ht.1).ne')
  have hq' : DifferentiableOn ℝ q (Ioo I.A x) := fun t ht =>
    (quotient_deriv hg (hA.trans ht.1).ne').differentiableAt.differentiableWithinAt
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope q hxI.1 hq hq'
  have hqA : q I.A = 0 := by
    change Y j I.A / I.A = 0
    rw [zero_of_outside_support hs (by simp : I.A ∉ Ioo I.A I.B), zero_div]
  have hd : deriv q u ≠ 0 := by
    rw [hdu, hqA, sub_zero]
    exact div_ne_zero (div_ne_zero hx (hA.trans hxI.1).ne') (sub_pos.mpr hxI.1).ne'
  have huI : u ∈ Ioo I.A I.B := ⟨hu.1, hu.2.trans hxI.2⟩
  have hp : 0 < ∫ x in 0..I.B, focusDensity I.B (Y j) x := by
    rw [focus_term_trim hA.le hAB.le hs]
    apply intervalIntegral.integral_pos hAB (focusDensity_continuousOn hA hg)
      (fun t ht => focusDensity_nonneg hA.le hAB.le g t ⟨ht.1.le, ht.2⟩)
    exact ⟨u, ⟨huI.1.le, huI.2.le⟩, mul_pos (mul_pos (mul_pos hB (sub_pos.mpr huI.2))
      (hA.trans huI.1)) (sq_pos_of_ne_zero hd)⟩
  exact (focus_term_summable hY).tsum_pos (fun k => intervalIntegral.integral_nonneg hB.le
      (focusDensity_nonneg le_rfl hB.le (Y k))) j hp


private theorem interval_integral_le_mul {a b C : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ x ∈ Icc a b, f x ≤ C * g x) :
    (∫ x in a..b, f x) ≤ C * ∫ x in a..b, g x := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc hab) hle

private theorem modularDensity_continuous {a b : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (modularDensity a b g) := by
  have h : Continuous (fun x => (x-a)*(b-x)/(b-a)) := by fun_prop
  exact h.mul ((hg.continuous_deriv (by norm_num)).pow 2)

private theorem modularDensity_nonneg {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ modularDensity a b g x :=
  mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
    (sub_nonneg.mpr hab)) (sq_nonneg _)

private theorem modular_term_summable {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    Summable (fun j => ∫ x in I.A..I.B, modularDensity I.A I.B (Y j) x) := by
  have hAB := (band_order I).2
  refine Summable.of_nonneg_of_le (fun j => intervalIntegral.integral_nonneg hAB.le
    (modularDensity_nonneg hAB.le (Y j))) (fun j => ?_)
    ((deriv_sq_summable hY).mul_left (I.B - I.A))
  have hD : Continuous (fun x => (deriv (Y j) x)^2) :=
    ((hY.2.1 j 2).continuous_deriv (by norm_num)).pow 2
  refine (interval_integral_le_mul (C := I.B-I.A) hAB.le
    (modularDensity_continuous (hY.2.1 j 2)).continuousOn
    hD.continuousOn (fun x hx => ?_)).trans ?_
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm (x - I.A), mul_div_assoc]
    have hm : (x-I.A)/(I.B-I.A) ≤ 1 :=
      (div_le_iff₀ (sub_pos.mpr hAB)).2 (by linarith [hx.2])
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) hm).trans (sub_le_sub_left hx.1 _)
  · rw [intervalIntegral.integral_of_le hAB.le]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (deriv_sq_integrable hY j) (ae_of_all _ fun _ => sq_nonneg _))
      (sub_nonneg.mpr hAB.le)

/-- The modular cost is strictly positive on the nonzero certified smooth domain. -/
theorem modular_pos {I : Band} {Y : Profile} (hY : smoothList Y I.range) (hne : Y ≠ 0) :
    0 < modular I Y := by
  classical
  have hAB := (band_order I).2
  obtain ⟨j, x, hx⟩ : ∃ j x, Y j x ≠ 0 := by
    by_contra! h
    exact hne (funext fun j => funext (h j))
  obtain ⟨K, _, hKI, hKs⟩ := hY.1
  have hs : tsupport (Y j) ⊆ Ioo I.A I.B := (hKs j).trans hKI
  have hxI := hs (subset_tsupport (Y j) hx)
  have hg := hY.2.1 j 2
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope (Y j) hxI.1 hg.continuous.continuousOn
    (hg.differentiable (by norm_num)).differentiableOn
  have hd : deriv (Y j) u ≠ 0 := by
    rw [hdu, zero_of_outside_support hs (by simp : I.A ∉ Ioo I.A I.B), sub_zero]
    exact div_ne_zero hx (sub_pos.mpr hxI.1).ne'
  have huI : u ∈ Ioo I.A I.B := ⟨hu.1, hu.2.trans hxI.2⟩
  have hp : 0 < ∫ x in I.A..I.B, modularDensity I.A I.B (Y j) x := by
    apply intervalIntegral.integral_pos hAB (modularDensity_continuous hg).continuousOn
      (fun t ht => modularDensity_nonneg hAB.le (Y j) t ⟨ht.1.le, ht.2⟩)
    exact ⟨u, ⟨huI.1.le, huI.2.le⟩, mul_pos (div_pos (mul_pos (sub_pos.mpr huI.1)
      (sub_pos.mpr huI.2)) (sub_pos.mpr hAB)) (sq_pos_of_ne_zero hd)⟩
  exact (modular_term_summable hY).tsum_pos (fun k => intervalIntegral.integral_nonneg hAB.le
    (modularDensity_nonneg hAB.le (Y k))) j hp

private theorem thin_weighted_square {l b : ℝ} (hl : l ≤ b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgl : g l = 0) :
    (∫ x in l..b, (g x)^2) ≤ 4 * (b-l) * ∫ x in l..b, (b-x) * (deriv g x)^2 := by
  let P (x : ℝ) := (g x)^2
  let E (x : ℝ) := (b-x) * (deriv g x)^2
  let T (x : ℝ) := 2 * (b-x) * g x * deriv g x
  have hP : Continuous P := hg.continuous.pow 2
  have hd := hg.continuous_deriv (by norm_num)
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hD (x : ℝ) : HasDerivAt (fun t => (b-t) * (g t)^2) (T x - P x) x := by
    have hd' := ((hasDerivAt_const x b).sub (hasDerivAt_id' x)).mul
      (((hg.differentiable (by norm_num) x).hasDerivAt).pow 2)
    apply hd'.congr_deriv
    simp only [T, P, Pi.pow_apply, Pi.sub_apply]
    ring
  have hTP : IntervalIntegrable (fun x => T x - P x) volume l b := (hT.sub hP).intervalIntegrable _ _
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) hTP
  rw [intervalIntegral.integral_sub (hT.intervalIntegrable l b) (hP.intervalIntegrable l b)] at hz
  norm_num [hgl] at hz
  have hUpper : (∫ x in l..b, T x) ≤ (1/2) * (∫ x in l..b, P x) +
      (2 * (b-l)) * ∫ x in l..b, E x := by
    let U (x : ℝ) := (1/2) * P x + (2 * (b-l)) * E x
    have hU : Continuous U := (continuous_const.mul hP).add (continuous_const.mul hE)
    have hu : (∫ x in l..b, T x) ≤ ∫ x in l..b, U x := by
      apply intervalIntegral.integral_mono_on hl (hT.intervalIntegrable _ _) (hU.intervalIntegrable _ _)
      intro x hx
      have h1 : T x ≤ (1/2) * P x + 2 * ((b-x) * deriv g x)^2 := by
        dsimp only [T, P]
        nlinarith only [sq_nonneg (g x - 2 * (b-x) * deriv g x)]
      have h2 : (b-x) * (b-x) ≤ (b-l) * (b-x) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hx.1 b) (sub_nonneg.mpr hx.2)
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (deriv g x))
      exact h1.trans (by dsimp only [U, E]; nlinarith only [h3])
    have hPi : IntervalIntegrable (fun x => (1/2) * P x) volume l b :=
      (continuous_const.mul hP).intervalIntegrable _ _
    have hEi : IntervalIntegrable (fun x => (2 * (b-l)) * E x) volume l b :=
      (continuous_const.mul hE).intervalIntegrable _ _
    simpa only [U, intervalIntegral.integral_add hPi hEi, intervalIntegral.integral_const_mul] using hu
  change (∫ x in l..b, P x) ≤ 4 * (b-l) * ∫ x in l..b, E x
  linarith only [hz, hUpper]

/-- A band-dependent constant for the relative focus and modular error. -/
def focusComparisonConstant (I : Band) : ℝ :=
  2 * (1 / I.A + 1 / (I.B - I.A) + 4 * (I.B^2 / I.A^3))

private theorem focusComparisonConstant_pos (I : Band) : 0 < focusComparisonConstant I := by
  have ⟨ha, hab⟩ := band_order I
  have hb := ha.trans hab
  unfold focusComparisonConstant
  positivity

private theorem thin_mode_comparison (I : Band) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ (I.B-I.A)/2) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : tsupport g ⊆ Ioo (I.B - h) I.B) :
    |(∫ x in 0..I.B, focusDensity I.B g x) - (∫ x in I.A..I.B, modularDensity I.A I.B g x)| ≤
      focusComparisonConstant I * h * ∫ x in I.A..I.B, modularDensity I.A I.B g x := by
  let a := I.A
  let b := I.B
  let l := b-h
  have ⟨ha, hab⟩ := band_order I
  have hb : 0 < b := ha.trans hab
  have hal : a ≤ l := by change I.A ≤ I.B - h; linarith
  have hl : l ≤ b := sub_le_self _ hh.le
  have hL : 0 < l := ha.trans_le hal
  have hgl : g l = 0 := zero_of_outside_support hs (by simp : l ∉ Ioo l b)
  have hfocus := focus_term_trim hL.le hl hs
  have hmod : (∫ x in a..b, modularDensity a b g x) =
      ∫ x in l..b, modularDensity a b g x := by
    apply integral_trim_left hal hl
    intro x hx
    have hg' : deriv g x = 0 := zero_of_outside_support (tsupport_deriv_subset.trans hs)
      (fun hm => hx.not_gt hm.1)
    rw [modularDensity, hg', zero_pow (by decide), mul_zero]
  let E (x : ℝ) := (b-x) * (deriv g x)^2
  let P (x : ℝ) := b * (b-x) / x * (deriv g x)^2
  let Q (x : ℝ) := b^2 / x^3 * (g x)^2
  let M := modularDensity a b g
  let S := ∫ x in l..b, E x
  let p := ∫ x in l..b, P x
  let q := ∫ x in l..b, Q x
  let m := ∫ x in l..b, M x
  have hDx := hg.continuous_deriv (by norm_num)
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hP : ContinuousOn P (Icc l b) := by
    have hc : Continuous (fun x : ℝ => b*(b-x)) := by fun_prop
    exact (hc.continuousOn.div continuous_id.continuousOn
      (fun x hx => (hL.trans_le hx.1).ne')).mul (hDx.pow 2).continuousOn
  have hQ : ContinuousOn Q (Icc l b) :=
    (continuousOn_const.div (continuous_id.pow 3).continuousOn
      (fun x hx => pow_ne_zero _ (hL.trans_le hx.1).ne')).mul (hg.continuous.pow 2).continuousOn
  have hM : ContinuousOn M (Icc l b) := (modularDensity_continuous hg).continuousOn
  have hS : 0 ≤ S := intervalIntegral.integral_nonneg hl
    (fun x hx => mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _))
  let α := h/(b-a)
  let β := h/a
  let γ := 4*h*(b^2/a^3)
  have hα : 0 ≤ α := div_nonneg hh.le (sub_nonneg.mpr hab.le)
  have hβ : 0 ≤ β := div_nonneg hh.le ha.le
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hhalf : α ≤ 1/2 := (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  have hPlo : S ≤ p := by
    apply intervalIntegral.integral_mono_on hl (hE.intervalIntegrable _ _) (hP.intervalIntegrable_of_Icc hl)
    intro x hx
    have hx' := hL.trans_le hx.1
    have hbx : 1 ≤ b/x := (le_div_iff₀ hx').2 (by simpa using hx.2)
    dsimp only [E, P]
    rw [mul_comm b (b-x), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sub_nonneg.mpr hx.2) hbx) (sq_nonneg _)
  have hPhi : p ≤ (1+β)*S := by
    apply interval_integral_le_mul hl hP hE.continuousOn
    intro x hx
    have hx' := hL.trans_le hx.1
    have hax : a ≤ x := hal.trans hx.1
    have hgap : b-x ≤ h := by dsimp [l] at hx; linarith [hx.1]
    have hd : (b-x)/x ≤ β := by
      exact (div_le_div_of_nonneg_right hgap hx'.le).trans (div_le_div_of_nonneg_left hh.le ha hax)
    have he : b/x ≤ 1+β := by
      have hsplit : b/x = 1 + (b-x)/x := by field_simp [hx'.ne']; ring
      rw [hsplit]
      exact add_le_add le_rfl hd
    dsimp only [P, E]
    rw [mul_comm b (b-x), mul_div_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hQlo : 0 ≤ q := intervalIntegral.integral_nonneg hl (fun x hx => by
    have hx' := hL.trans_le hx.1
    dsimp only [Q]
    positivity)
  have hQhi : q ≤ γ*S := by
    have hQ' : q ≤ (b^2/a^3) * ∫ x in l..b, (g x)^2 := by
      apply interval_integral_le_mul hl hQ (hg.continuous.pow 2).continuousOn
      intro x hx
      have hax : a ≤ x := hal.trans hx.1
      dsimp only [Q]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sq_nonneg b) (pow_pos ha 3) (pow_le_pow_left₀ ha.le hax 3))
        (sq_nonneg _)
    have hW := thin_weighted_square hl hg hgl
    have hW' := mul_le_mul_of_nonneg_left hW (show 0 ≤ b^2/a^3 by positivity)
    refine hQ'.trans (hW'.trans_eq ?_)
    change (b^2/a^3) * (4 * (b-l) * S) = γ * S
    dsimp only [γ, l]
    ring
  have hMhi : m ≤ S := by
    apply intervalIntegral.integral_mono_on hl (hM.intervalIntegrable_of_Icc hl) (hE.intervalIntegrable _ _)
    intro x hx
    have hw : (x-a)/(b-a) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith [hx.2])
    dsimp only [M, modularDensity, E]
    rw [mul_comm (x-a), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) hw) (sq_nonneg _)
  have hMlo : (1-α)*S ≤ m := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hl ((continuous_const.mul hE).intervalIntegrable _ _)
      (hM.intervalIntegrable_of_Icc hl)
    intro x hx
    have hgap : b-x ≤ h := by dsimp [l] at hx; linarith [hx.1]
    have h' := div_le_div_of_nonneg_right hgap (sub_nonneg.mpr hab.le)
    have hw : 1-α ≤ (x-a)/(b-a) := by
      have hBA : b-a ≠ 0 := (sub_pos.mpr hab).ne'
      have he : (x-a)/(b-a) = 1-(b-x)/(b-a) := by
        field_simp [hBA]
        ring
      rw [he]
      exact sub_le_sub_left h' 1
    change (1-α) * ((b-x) * (deriv g x)^2) ≤ (x-a)*(b-x)/(b-a) * (deriv g x)^2
    rw [mul_comm (x-a), mul_div_assoc, ← mul_assoc, mul_comm (1-α) (b-x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hSm : S ≤ 2*m := by nlinarith only [hMlo, mul_le_mul_of_nonneg_right hhalf hS]
  have hcap : |p-q-m| ≤ (α+β+γ)*S := by
    apply abs_le.mpr
    have h₁ := mul_nonneg (add_nonneg hα hβ) hS
    have h₂ := mul_nonneg hγ hS
    constructor <;> nlinarith only [hPlo, hPhi, hQlo, hQhi, hMlo, hMhi, h₁, h₂]
  have hc : (α+β+γ)*(2*m) = focusComparisonConstant I * h * m := by
    dsimp only [α, β, γ, a, b, focusComparisonConstant]
    ring
  rw [hfocus, focus_term_by_parts hL hl hg hgl, hmod]
  change |p-q-m| ≤ focusComparisonConstant I * h * m
  exact hcap.trans ((mul_le_mul_of_nonneg_left hSm (add_nonneg (add_nonneg hα hβ) hγ)).trans_eq hc)

/-- The relative error on the thin layer is uniform in every angular mode
and every smooth profile supported in the layer. -/
theorem focus_modular_thin_bound (I : Band) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ (I.B-I.A)/2) {Y : Profile} (hY : smoothList Y I.range)
    (hL : smoothList Y (Ioo (I.B-h) I.B)) :
    |focus I Y - modular I Y| ≤ focusComparisonConstant I * h * modular I Y := by
  obtain ⟨K, _, hKL, hKs⟩ := hL.1
  let F (j : ModeIndex) := ∫ x in 0..I.B, focusDensity I.B (Y j) x
  let M (j : ModeIndex) := ∫ x in I.A..I.B, modularDensity I.A I.B (Y j) x
  let C := focusComparisonConstant I * h
  have hF : Summable F := focus_term_summable hY
  have hM : Summable M := modular_term_summable hY
  have hCM : Summable (fun j => C*M j) := hM.mul_left C
  have h (j : ModeIndex) : |F j - M j| ≤ C * M j :=
    thin_mode_comparison I hh hsmall (hY.2.1 j 2) ((hKs j).trans hKL)
  have hneg : (∑' j, M j) ≤ (∑' j, F j) + C * ∑' j, M j := by
    rw [← tsum_mul_left, ← hF.tsum_add hCM]
    exact hM.tsum_le_tsum (fun j => by linarith [(abs_le.mp (h j)).1]) (hF.add hCM)
  have hpos : (∑' j, F j) ≤ (∑' j, M j) + C * ∑' j, M j := by
    rw [← tsum_mul_left, ← hM.tsum_add hCM]
    exact hF.tsum_le_tsum (fun j => by linarith [(abs_le.mp (h j)).2]) (hM.add hCM)
  change |(∑' j, F j) - (∑' j, M j)| ≤ C * ∑' j, M j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative focus and modular errors tend to zero uniformly over the full
smooth profile class on the true shrinking support. -/
theorem eventually_focus_modular (I : Band) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y, smoothList Y I.range →
      smoothList Y (Ioo (I.B-h) I.B) → |focus I Y - modular I Y| ≤ ε * modular I Y := by
  let C := focusComparisonConstant I
  have hC : 0 < C := focusComparisonConstant_pos I
  let δ := min ((I.B-I.A)/2) (ε/C)
  have hδ : 0 < δ := lt_min (by linarith [(band_order I).2]) (div_pos hε hC)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h hh hlt Y hY hL
  have hSp : h ≤ (I.B-I.A)/2 := hlt.le.trans (min_le_left _ _)
  have hBe : C * h ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (hlt.le.trans (min_le_right _ _))
  have hm : 0 ≤ modular I Y := by
    by_cases hzero : Y = 0
    · simp [hzero, modular]
    · exact (modular_pos hY hzero).le
  exact (focus_modular_thin_bound I hh hSp hY hL).trans (mul_le_mul_of_nonneg_right hBe hm)

/-- The ratio converges to one uniformly on the nonzero smooth profiles in
shrinking outer layers. -/
theorem eventually_focus_div_modular (I : Band) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y, smoothList Y I.range →
      smoothList Y (Ioo (I.B-h) I.B) → Y ≠ 0 → |focus I Y / modular I Y - 1| ≤ ε := by
  filter_upwards [eventually_focus_modular I hε] with h hh Y hY hL hn
  have hm := modular_pos hY hn
  rw [← div_self hm.ne', ← sub_div, abs_div, abs_of_pos hm]
  exact (div_le_iff₀ hm).2 (hh Y hY hL)

end QG.Scalar.Laboratory
