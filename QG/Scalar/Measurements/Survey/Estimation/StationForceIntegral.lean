import QG.Canonical.Impulse
import QG.Scalar.Fields.Peierls.WaitPhaseDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! The displacement and chronological phase of a real force in amplitude space. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson
open scoped InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationForceVector (g : ℝ → Amp) (h : ℝ → ℝ) (t : ℝ) : RealFrameAmbient :=
  (h t : ℂ) • ampLp (g t)
def stationForcePrefix (g : ℝ → Amp) (h : ℝ → ℝ) (a t : ℝ) : RealFrameAmbient :=
  ∫ s in a..t, stationForceVector g h s
def stationForcePhase (g : ℝ → Amp) (h : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, (⟪stationForceVector g h s, stationForcePrefix g h a s⟫_ℂ).im

theorem stationForceIntegral (g : ℝ → Amp) (h : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hg : ∀ t, Amplitude (g t)) (hs : tsupport h ⊆ Set.Icc a b)
    (hc : Continuous (stationForceVector g h)) :
    (∀ t, Amplitude (frameRep (stationForcePrefix g h a t)) ∧
      ampLp (frameRep (stationForcePrefix g h a t)) = stationForcePrefix g h a t ∧
      HasDerivAt (stationForcePrefix g h a) (stationForceVector g h t) t ∧
      HasDerivAt (stationForcePhase g h a)
        (⟪stationForceVector g h t, stationForcePrefix g h a t⟫_ℂ).im t) ∧
    stationForcePrefix g h a b = (∫ t, stationForceVector g h t) ∧
    stationForcePhase g h a b = ScalarModel.Stations.phaseSample g h := by
  classical
  let F := stationForceVector g h
  let P := stationForcePrefix g h a
  let phaseIntegrand (t : ℝ) := (⟪F t, P t⟫_ℂ).im
  have hPrefix (t : ℝ) : HasDerivAt P (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hPrefixCont : Continuous P :=
    continuous_iff_continuousAt.mpr fun t => (hPrefix t).continuousAt
  have hPhaseCont : Continuous phaseIntegrand :=
    Complex.continuous_im.comp (hc.inner hPrefixCont)
  have hPhase (t : ℝ) : HasDerivAt (stationForcePhase g h a) (phaseIntegrand t) t :=
    intervalIntegral.integral_hasDerivAt_right (hPhaseCont.intervalIntegrable a t)
      hPhaseCont.stronglyMeasurable.stronglyMeasurableAtFilter hPhaseCont.continuousAt
  have hScreen (t : ℝ) : F t ∈ Fields.screenSpace :=
    Fields.screenSpace.smul_mem (h t) (Fields.ampLp_mem_screenSpace (hg t))
  have hZero (t : ℝ) (ht : t ∉ Set.Icc a b) : F t = 0 := by
    have hz : h t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hs hm)
    simp [F, stationForceVector, hz]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    let v : Fields.screenSpace := ⟨P t, Fields.screenSpace_intervalIntegral hc hScreen a t⟩
    exact ⟨Fields.screen_valid v, Fields.screen_rep v, hPrefix t, hPhase t⟩
  · change (∫ t in a..b, F t) = ∫ t, F t
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hZero
  have hCompact : HasCompactSupport F := by
    apply (isCompact_Icc (a := a) (b := b)).of_isClosed_subset (isClosed_tsupport F)
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hOutside
    exact ht (hZero t hOutside)
  have hInt : Integrable F := hc.integrable_of_hasCompactSupport hCompact
  let ordered : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let pairValue (p : ℝ × ℝ) := (⟪F p.1, F p.2⟫_ℂ).im
  have hPairCont : Continuous pairValue :=
    Complex.continuous_im.comp ((hc.comp continuous_fst).inner (hc.comp continuous_snd))
  have hOrderedInt : Integrable (ordered.indicator pairValue) ((volume : Measure ℝ).prod volume) := by
    apply Integrable.indicator _ (measurableSet_lt measurable_snd measurable_fst)
    apply (hInt.norm.mul_prod hInt.norm).mono' hPairCont.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      simpa only [pairValue, Real.norm_eq_abs] using
        (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (F p.1) (F p.2))
  have hPair (s t : ℝ) : pairValue (s,t) = h s * h t * (pairAmp (g s) (g t)).im := by
    simp only [pairValue, F, stationForceVector, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ampLp_inner (hg s) (hg t),
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_comm (h t) (h s)]
  have hOrdered :
      (fun p : ℝ × ℝ => if p.2 < p.1 then h p.1 * h p.2 * (pairAmp (g p.1) (g p.2)).im else 0) =
        ordered.indicator pairValue := by
    funext p
    rcases p with ⟨s,t⟩
    by_cases hp : (s,t) ∈ ordered
    · have hj : t < s := hp
      rw [ite_eq_left hj, Set.indicator_of_mem hp, hPair]
    · have hj : ¬ t < s := hp
      rw [ite_eq_right hj, Set.indicator_of_notMem hp]
  have hSection (t : ℝ) :
      (∫ s, ordered.indicator pairValue (t,s)) = ∫ s in Set.Iio t, pairValue (t,s) :=
    integral_indicator measurableSet_Iio
  have hOrderedPrefix (t : ℝ) (ht : a ≤ t) :
      (∫ s, ordered.indicator pairValue (t,s)) = phaseIntegrand t := by
    rw [hSection, ← integral_Iic_eq_integral_Iio]
    calc
      _ = ∫ s in Set.Icc a t, pairValue (t,s) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
          (fun _ hs => hs.2)
        intro s hs
        have ha : s < a := lt_of_not_ge fun h => hs.2 ⟨h,hs.1⟩
        simp only [pairValue, hZero s (fun h => (not_le_of_gt ha) h.1),
          inner_zero_right, Complex.zero_im]
      _ = ∫ s in a..t, pairValue (t,s) := by
        rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
      _ = _ := by
        let L := Complex.imCLM.comp ((innerSL ℂ (F t)).restrictScalars ℝ)
        exact L.intervalIntegral_comp_comm (hc.intervalIntegrable a t)
  calc
    _ = ∫ t in Set.Icc a b, phaseIntegrand t := by
      change (∫ t in a..b, phaseIntegrand t) = _
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ = ∫ t in Set.Icc a b, ∫ s, ordered.indicator pairValue (t,s) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (hOrderedPrefix t ht.1).symm
    _ = ∫ t, ∫ s, ordered.indicator pairValue (t,s) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [hSection]
      simp only [pairValue, hZero t ht, inner_zero_left, Complex.zero_im, integral_zero]
    _ = ScalarModel.Stations.phaseSample g h := by
      rw [← integral_prod _ hOrderedInt, ScalarModel.Stations.phaseSample, Measure.volume_eq_prod, hOrdered]

end QG.Scalar.Measurements.Stations
