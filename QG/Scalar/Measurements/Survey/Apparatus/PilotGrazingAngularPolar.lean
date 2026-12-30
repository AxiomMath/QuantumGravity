import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularProjection
import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit
import QG.Scalar.Scattering.LateTime.Waves.PairPolarMeasure

/-! Polar integration lifts the pointwise spherical projection to the original
Lebesgue amplitude, including the measurable coefficient witnesses. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Canonical.StationSources Canonical.StationPlacement
open QG.Scalar.Barriers (modes)
open private tensorCoeff tensorFibre tensorFibre_continuous tensorFibre_screen screen_finsetSum
  tensorBandProjection tensorBandProjection_continuous grazingBandModes tensorBandProjection_attach from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularProjection
open private tensorHarmonic_continuousOn from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
open private integral_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

set_option autoImplicit false
set_option maxHeartbeats 2500000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def grazingRadialCoeff (a : Amp) (l : ℕ) (j : Fin (2*l+1)) (r : ℝ) : ℂ :=
  if h : 2 ≤ l then tensorCoeff ⟨.odd, l, j, fun _ => h⟩ (fun n => a (r • n.val)) else 0

private def grazingRadialProjection (A : Annulus) (a : Amp) : Amp :=
  fun p => Sum.elim (fun ij =>
    ∑ l ∈ A.band.attach, ∑ j : Fin (2*l.val+1), grazingRadialCoeff a l.val j ‖p‖ *
      (tensorHarmonic modes
        ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩
        (direction p) ij.1 ij.2 : ℂ)) (fun _ => 0)

private theorem grazingDirection_polar {r : ℝ} (hr : 0 < r) (n : Angle) :
    ‖r • n.val‖ = r ∧ direction (r • n.val) = n.val := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have h : ‖r • n.val‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
  exact ⟨h, by rw [direction, h, inv_smul_smul₀ hr.ne']⟩

private theorem grazingRadialProjection_polar (A : Annulus) (a : Amp) {r : ℝ} (hr : 0 < r)
    (n : Angle) :
    grazingRadialProjection A a (r • n.val) =
      tensorBandProjection (grazingBandModes A)
        (fun j => tensorCoeff j (fun m => a (r • m.val))) n := by
  obtain ⟨hNorm, hDir⟩ := grazingDirection_polar hr n
  funext i
  cases i with
  | inr u => simp [grazingRadialProjection, tensorBandProjection, tensorFibre]
  | inl ab =>
    rcases ab with ⟨x,y⟩
    change grazingRadialProjection A a (r • n.val) (tt x y) =
      tensorBandProjection (grazingBandModes A)
        (fun j => tensorCoeff j (fun m => a (r • m.val))) n (tt x y)
    rw [tensorBandProjection_attach]
    simp only [grazingRadialProjection, tt, Sum.elim_inl, hNorm, hDir]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [grazingRadialCoeff, dite_eq_left (A.degrees.1.trans (Finset.mem_Icc.mp l.property).1)]

private theorem grazingRadialCoeff_measurable {a : Amp}
    (ha : ∀ i, Measurable (fun k => a k i)) (l : ℕ) (j : Fin (2*l+1)) :
    Measurable (grazingRadialCoeff a l j) := by
  by_cases hl : 2 ≤ l
  · let J : ModeIndex := ⟨.odd, l, j, fun _ => hl⟩
    have h (i b : Axis) : Measurable (fun z : ℝ × Angle =>
        tensorFibre J z.2.val (tt i b) * a (z.1 • z.2.val) (tt i b)) :=
      ((tensorFibre_continuous J i b).measurable.comp measurable_snd).mul
        ((ha (tt i b)).comp (measurable_fst.smul measurable_snd.subtype_val))
    have hs : Measurable (fun z : ℝ × Angle => ∑ i : Axis, ∑ b : Axis,
        tensorFibre J z.2.val (tt i b) * a (z.1 • z.2.val) (tt i b)) :=
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun b _ => h i b
    have hEq : grazingRadialCoeff a l j = fun r => tensorCoeff J (fun m => a (r • m.val)) :=
      funext fun r => by simp [grazingRadialCoeff, hl, J]
    rw [hEq]
    exact hs.stronglyMeasurable.integral_prod_right'.measurable
  · have hEq : grazingRadialCoeff a l j = fun _ => 0 :=
      funext fun r => by simp [grazingRadialCoeff, hl]
    rw [hEq]
    exact measurable_const

private theorem grazingRadialProjection_measurable (A : Annulus) {a : Amp}
    (ha : ∀ i, Measurable (fun k => a k i)) (i : Component) :
    Measurable (fun p => grazingRadialProjection A a p i) := by
  cases i with
  | inr u => exact measurable_const
  | inl ab =>
    have hDir : Measurable direction := measurable_id.norm.inv.smul measurable_id
    simp only [grazingRadialProjection, Sum.elim_inl]
    apply Finset.measurable_sum
    intro l _
    apply Finset.measurable_sum
    intro j _
    let J : ModeIndex :=
      ⟨.odd, l.val, j, fun _ => A.degrees.1.trans (Finset.mem_Icc.mp l.property).1⟩
    have hc : Measurable (fun p : Space3 => (tensorHarmonic modes J p ab.1 ab.2 : ℂ)) :=
      (Complex.ofRealCLM.continuous.comp_continuousOn (tensorHarmonic_continuousOn modes J _ _))
        |>.measurable_of_countable_compl (by simp)
    exact ((grazingRadialCoeff_measurable ha l.val j).comp measurable_id.norm).mul (hc.comp hDir)

private theorem grazingAngular_lintegral_polar {g : Space3 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ k, g k) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) *
      (∫⁻ n : Angle, g (r • n.val) ∂solid) := by
  rw [QG.Scalar.Scattering.lintegral_momentum_polar hg]
  have hm : Measurable (fun z : Angle × ℝ => ENNReal.ofReal (z.2^2) * g (z.2 • z.1.val)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
      (hg.comp (measurable_snd.smul measurable_fst.subtype_val))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hs : Measurable (fun n : Angle => g (r • n.val)) :=
    hg.comp ((continuous_subtype_val : Continuous (Subtype.val : Angle → Space3)).const_smul r).measurable
  exact lintegral_const_mul _ hs

private theorem grazingAngular_lintegral_le {e g : Space3 → ℝ}
    (he : Measurable e) (hg : Measurable g)
    (he0 : ∀ k, 0 ≤ e k) (hg0 : ∀ k, 0 ≤ g k)
    (heI : ∀ r : ℝ, 0 < r → Integrable (fun n : Angle => e (r • n.val)) solid)
    (hgI : ∀ r : ℝ, 0 < r → Integrable (fun n : Angle => g (r • n.val)) solid)
    (h : ∀ r : ℝ, 0 < r → (∫ n : Angle, e (r • n.val) ∂solid) ≤
      ∫ n : Angle, g (r • n.val) ∂solid) :
    (∫⁻ k, ENNReal.ofReal (e k)) ≤ ∫⁻ k, ENNReal.ofReal (g k) := by
  have hmE : Measurable (fun k => ENNReal.ofReal (e k)) := ENNReal.measurable_ofReal.comp he
  have hmG : Measurable (fun k => ENNReal.ofReal (g k)) := ENNReal.measurable_ofReal.comp hg
  rw [grazingAngular_lintegral_polar hmE, grazingAngular_lintegral_polar hmG]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h' : (∫⁻ n : Angle, ENNReal.ofReal (e (r • n.val)) ∂solid) ≤
      ∫⁻ n : Angle, ENNReal.ofReal (g (r • n.val)) ∂solid := by
    rw [← ofReal_integral_eq_lintegral_ofReal (heI r hr) (ae_of_all _ fun _ => he0 _),
      ← ofReal_integral_eq_lintegral_ofReal (hgI r hr) (ae_of_all _ fun _ => hg0 _)]
    exact ENNReal.ofReal_le_ofReal (h r hr)
  exact mul_le_mul_of_nonneg_left h' zero_le

theorem grazingAngularTail_of_sphere_bound (A : Annulus) {a : Amp}
    (ha : Amplitude a) (hMeas : ∀ i, Measurable (fun k => a k i))
    (hCont : ∀ r : ℝ, 0 < r → ∀ x y, Continuous (fun n : Angle => a (r • n.val) (tt x y)))
    (hSc : ∀ k, a k sc = 0)
    {g : Space3 → ℝ} (hg : Measurable g) (hg0 : ∀ k, 0 ≤ g k) (hgI : Integrable g)
    (hgSphere : ∀ r : ℝ, 0 < r → Integrable (fun n : Angle => g (r • n.val)) solid)
    (hbound : ∀ r : ℝ, 0 < r →
      let U : Angle → Fibre := fun n => a (r • n.val)
      let P := tensorBandProjection (grazingBandModes A) (fun j => tensorCoeff j U)
      (∫ n : Angle, ∑ x : Axis, ∑ y : Axis, ‖(U n - P n) (tt x y)‖^2 ∂solid) ≤
        ∫ n : Angle, g (r • n.val) ∂solid)
    {D : ℝ} (hD : 0 ≤ D) (hPrice : (∫ k, g k) ≤ D^2) :
    angularTail modes D A a := by
  let P := grazingRadialProjection A a
  let e := a - P
  have hP := grazingRadialProjection_measurable A hMeas
  have he (i : Component) : Measurable (fun k => e k i) := (hMeas i).sub (hP i)
  have heM : Measurable (ScalarModel.sq e) :=
    Finset.measurable_sum _ fun i _ => (he i).norm.pow_const 2
  have he0 (k : Space3) : 0 ≤ ScalarModel.sq e k := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE (r : ℝ) (hr : 0 < r) (n : Angle) :
      ScalarModel.sq e (r • n.val) =
        ∑ x : Axis, ∑ y : Axis,
          ‖(a (r • n.val) - tensorBandProjection (grazingBandModes A)
             (fun j => tensorCoeff j (fun m => a (r • m.val))) n) (tt x y)‖^2 := by
    unfold ScalarModel.sq
    rw [Fintype.sum_sum_type]
    have hSc' : ∀ u : Unit, e (r • n.val) (.inr u) = 0 := by
      intro u
      cases u
      exact sub_eq_zero.mpr (hSc _)
    simp only [hSc', norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
      Fintype.sum_prod_type]
    simp only [e, P, Pi.sub_apply, grazingRadialProjection_polar A a hr, tt]
  have heI (r : ℝ) (hr : 0 < r) : Integrable (fun n : Angle => ScalarModel.sq e (r • n.val)) solid := by
    simp_rw [hE r hr]
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      ((hCont r hr x y).sub (tensorBandProjection_continuous _ _ x y)).norm.pow 2
  have hEL := grazingAngular_lintegral_le heM hg he0 hg0 heI hgSphere
    (fun r hr => by simp_rw [hE r hr]; exact hbound r hr)
  have hEI : Integrable (ScalarModel.sq e) :=
    ⟨heM.aestronglyMeasurable, by
      change (∫⁻ k, ‖ScalarModel.sq e k‖ₑ) < ∞
      simp_rw [Real.enorm_eq_ofReal (he0 _)]
      refine hEL.trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg0)]
      exact ENNReal.ofReal_lt_top⟩
  have hPS : ∀ᵐ k ∂volume, Screen k (P k) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let r := ‖k‖
    let n : Angle := ⟨direction k, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hk)⟩
    have hr : 0 < r := norm_pos_iff.mpr hk
    have heq : r • n.val = k := smul_inv_smul₀ hr.ne' k
    rw [← heq, show P = grazingRadialProjection A a from rfl, grazingRadialProjection_polar A a hr]
    apply QG.Scalar.Scattering.screen_of_smul (inv_ne_zero hr.ne')
    rw [inv_smul_smul₀ hr.ne']
    exact screen_finsetSum _ _ _ fun j _ => screen_smul _ (tensorFibre_screen j n)
  have heA : Amplitude e := by
    refine ⟨fun i => ?_, ?_⟩
    · apply (memLp_two_iff_integrable_sq_norm (he i).aestronglyMeasurable).2
      refine hEI.mono' ((he i).norm.pow_const 2).aestronglyMeasurable ?_
      exact ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖e k j‖) (Finset.mem_univ i)
    · filter_upwards [ha.2, hPS] with k hka hkP
      exact screen_add hka (by simpa only [neg_one_smul] using screen_smul (-1) hkP)
  have hPA : Amplitude P := by
    simpa only [e, sub_sub_cancel] using amplitude_sub ha heA
  have hNorm : normAmp e ^ 2 ≤ ∫ k, g k := by
    rw [← integral_sq heA]
    have h := hEL
    rw [← ofReal_integral_eq_lintegral_ofReal hEI (ae_of_all _ he0),
      ← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg0)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0)).mp h
  exact ⟨grazingRadialCoeff a, hPA, heA,
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hD (hNorm.trans hPrice)⟩

end QG.Scalar.Laboratory.NativePilotAdmission
