import QG.ScalarModel.Amplitudes
import QG.Spectral.Forms
import QG.Recognition.Vacuum

/-! Subtracting the unit shift from a spectral form bounded below by the Hilbert norm. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel Recognition Spectral

variable {H : Hilbert}

private theorem integral_one_law (S : Spectrum H) (v : H.E) :
    (∫ _ : ℝ, (1 : ℝ) ∂S.law v) = ‖v‖ ^ 2 := by
  rw [integral_const, lawMass S, smul_eq_mul, mul_one]

/-- A unit lower bound on the form excludes every spectral event below one. -/
theorem shiftedForm_noMassBelowOne (S : Spectrum H) (hS : S.nonnegative)
    (hlower : ∀ v ∈ S.root.domain, ‖v‖ ^ 2 ≤ rawMean S v) :
    S.P (Set.Iio 1) = 0 := by
  let s : Set ℝ := Set.Ico 0 1
  have hs : MeasurableSet s := measurableSet_Ico
  have hzero (v : H.E) : S.P s v = 0 := by
    let z := S.P s v
    let := S.finite z
    have hz : ∀ᵐ e ∂S.law z, e ∈ s := by
      change ∀ᵐ e ∂S.law (S.P s v), e ∈ s
      rw [projLaw S hs]
      exact ae_restrict_mem hs
    have hi : Integrable (fun e : ℝ => e) (S.law z) := by
      apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
      filter_upwards [hz] with e he
      exact (Real.norm_of_nonneg he.1).trans_le he.2.le
    have hmoment := hlower z ((rootDom hS z).mpr hi)
    have hneg : 0 ≤ᵐ[S.law z] (fun e : ℝ => 1 - e) :=
      hz.mono fun e he => sub_nonneg.mpr he.2.le
    have hdiff : Integrable (fun e : ℝ => 1 - e) (S.law z) := (integrable_const 1).sub hi
    have hintegral : (∫ e, (1 - e) ∂S.law z) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hneg)
      rw [integral_sub (integrable_const 1) hi, integral_one_law]
      exact sub_nonpos.mpr hmoment
    have heq := (integral_eq_zero_iff_of_nonneg_ae hneg hdiff).mp hintegral
    have hfalse : ∀ᵐ _ ∂S.law z, False := by
      filter_upwards [hz, heq] with e he heq'
      exact (sub_pos.mpr he.2).ne' heq'
    have hm : S.law z Set.univ = 0 := by simpa [ae_iff] using hfalse
    have h := (lawZero S MeasurableSet.univ z).mp hm
    simpa only [S.unit, one_apply_eq_self] using h
  apply ContinuousLinearMap.ext
  intro v
  change S.P (Set.Iio 1) v = 0
  apply (lawZero S measurableSet_Iio v).mp
  have hscompl : ∀ᵐ e ∂S.law v, e ∉ s := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using (lawZero S hs v).mpr (hzero v)
  have habove : ∀ᵐ e ∂S.law v, 1 ≤ e := by
    filter_upwards [positiveAE hS v, hscompl] with e he hne
    exact le_of_not_gt (fun hlt => hne ⟨he, hlt⟩)
  rw [ae_iff, show {e : ℝ | ¬ 1 ≤ e} = Set.Iio 1 by ext e; exact not_le] at habove
  exact habove

/-- The spectral resolution with the unit energy shift removed. -/
abbrev unshiftFormSpectrum (S : Spectrum H) : Spectrum H := addSpectrum S (-1)

private theorem unshiftMeasurable : Measurable (fun e : ℝ => e - 1) :=
  measurable_id.sub_const 1

theorem unshiftFormSpectrum_event (S : Spectrum H) (s : Set ℝ) :
    (unshiftFormSpectrum S).P s = S.P ((fun e : ℝ => e - 1) ⁻¹' s) := by
  change S.P ((fun e : ℝ => e + -1) ⁻¹' s) = _
  simp only [sub_eq_add_neg]

theorem unshiftFormSpectrum_law (S : Spectrum H) (v : H.E) :
    (unshiftFormSpectrum S).law v = (S.law v).map (fun e : ℝ => e - 1) := by
  change (S.law v).map (fun e : ℝ => e + -1) = _
  simp only [sub_eq_add_neg]

theorem unshiftFormSpectrum_nonnegative (S : Spectrum H) (hS : S.nonnegative)
    (hlower : ∀ v ∈ S.root.domain, ‖v‖ ^ 2 ≤ rawMean S v) :
    (unshiftFormSpectrum S).nonnegative := by
  change (unshiftFormSpectrum S).P (Set.Iio 0) = 0
  rw [unshiftFormSpectrum_event, show (fun e : ℝ => e - 1) ⁻¹' Set.Iio 0 = Set.Iio 1 by
    ext e
    change e - 1 < 0 ↔ e < 1
    exact sub_neg]
  exact shiftedForm_noMassBelowOne S hS hlower

/-- The shift preserves the full square-root form domain. -/
theorem unshiftFormSpectrum_root_domain (S : Spectrum H) (hS : S.nonnegative)
    (hC : (unshiftFormSpectrum S).nonnegative) :
    (unshiftFormSpectrum S).root.domain = S.root.domain := by
  ext v
  let := S.finite v
  rw [rootDom hC, rootDom hS, unshiftFormSpectrum_law]
  change Integrable id ((S.law v).map (fun e : ℝ => e - 1)) ↔ Integrable _ _
  rw [integrable_map_measure continuous_id.aestronglyMeasurable unshiftMeasurable.aemeasurable]
  change Integrable (fun e : ℝ => e - 1) (S.law v) ↔ Integrable (fun e : ℝ => e) (S.law v)
  refine ⟨fun h => ?_, fun h => h.sub (integrable_const 1)⟩
  simpa only [Pi.add_def, sub_add_cancel] using h.add (integrable_const (1 : ℝ))

/-- The unshifted first moment subtracts the squared ambient norm. -/
theorem unshiftFormSpectrum_rawMean (S : Spectrum H) (hS : S.nonnegative)
    {v : H.E} (hv : v ∈ S.root.domain) :
    rawMean (unshiftFormSpectrum S) v = rawMean S v - ‖v‖ ^ 2 := by
  let := S.finite v
  unfold rawMean ScalarModel.firstMoment
  rw [unshiftFormSpectrum_law, integral_map unshiftMeasurable.aemeasurable
    continuous_id.aestronglyMeasurable]
  change (∫ e, (e - 1) ∂S.law v) = (∫ e, e ∂S.law v) - ‖v‖ ^ 2
  rw [integral_sub ((rootDom hS v).mp hv) (integrable_const 1), integral_one_law]

/-- The shifted root distance is the square sum of the ambient distance
and the unshifted root distance. -/
theorem unshiftFormSpectrum_root_dist_sq (S : Spectrum H) (hS : S.nonnegative)
    (hC : (unshiftFormSpectrum S).nonnegative) {v w a b c d : H.E}
    (hva : Graph S.root v a) (hwb : Graph S.root w b)
    (hvc : Graph (unshiftFormSpectrum S).root v c) (hwd : Graph (unshiftFormSpectrum S).root w d) :
    ‖a - b‖ ^ 2 = ‖v - w‖ ^ 2 + ‖c - d‖ ^ 2 := by
  have hSsub := graphSub hva hwb
  have hCsub := graphSub hvc hwd
  have hm := unshiftFormSpectrum_rawMean S hS hSsub.choose
  change (∫ e, e ∂(unshiftFormSpectrum S).law (v - w)) =
    (∫ e, e ∂S.law (v - w)) - ‖v - w‖ ^ 2 at hm
  rw [← rootMoment hC hCsub, ← rootMoment hS hSsub] at hm
  linarith

/-- Commutation with the shifted spectral projections survives the pushforward. -/
theorem unshiftFormSpectrum_event_commute (S : Spectrum H) (D : Op H)
    (hD : ∀ s : Set ℝ, MeasurableSet s → Commute D (S.P s))
    (s : Set ℝ) (hs : MeasurableSet s) : Commute D ((unshiftFormSpectrum S).P s) := by
  rw [unshiftFormSpectrum_event]
  exact hD _ (unshiftMeasurable hs)

/-- A vector fixed by the shifted generator belongs to the unshifted zero event. -/
theorem unshiftFormSpectrum_project_zero (S : Spectrum H) {v : H.E}
    (h : Graph S.operator v v) : (unshiftFormSpectrum S).P {0} v = v := by
  apply projectGround
  have hg := (addSpectrumGraph S (-1) v v).mpr h
  simpa only [neg_smul, one_smul, add_neg_cancel] using hg

end QG.Scalar.Fields
