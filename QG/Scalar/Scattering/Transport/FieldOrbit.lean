import QG.Scalar.Scattering.Transport.FieldOrbitAbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Oscillatory decay for an angular phase varying along a preserving orbit. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private cis_integral_tendsto from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
open private fieldOrbit_map_absolutelyContinuous from QG.Scalar.Scattering.Transport.FieldOrbitAbsolutelyContinuous

private theorem fieldOrbit_measurable_cis (t : ℝ) :
    Measurable (fun r : ℝ => cis (-(t * r))) := by
  unfold cis
  fun_prop

private theorem fieldOrbit_integrable_phase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → ℝ} (he : Measurable e) {f : X → ℂ} (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => f x * cis (-(t * e x))) μ :=
  hf.mul_bdd ((fieldOrbit_measurable_cis t).comp he).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_exp_I_mul_ofReal (-(t * e x))).le)

private theorem fieldOrbit_tendsto_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → ℝ} (he : Measurable e) (heac : μ.map e ≪ (volume : Measure ℝ))
    {g : X → ℝ} (hg : Integrable g μ) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Tendsto (fun t : ℝ => ∫ x, (g x : ℂ) * cis (-(t * e x)) ∂μ) (cocompact ℝ) (𝓝 0) := by
  let σ := μ.withDensity (fun x => ENNReal.ofReal (g x))
  let ν := σ.map e
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure ν := σ.isFiniteMeasure_map e
  have hac : ν ≪ (volume : Measure ℝ) :=
    ((withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (g x))).map he).trans heac
  let F (x : ℝ) : ℂ := (ν.rnDeriv volume x).toReal
  refine (cis_integral_tendsto F).congr fun t => ?_
  have hmeas := fieldOrbit_measurable_cis t
  calc
    (∫ x, cis (-(t * x)) * F x) = ∫ x, (ν.rnDeriv volume x).toReal • cis (-(t * x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [F, Complex.real_smul, mul_comm]
    _ = ∫ x, cis (-(t * x)) ∂ν := integral_rnDeriv_smul hac
    _ = ∫ x, cis (-(t * e x)) ∂σ := integral_map he.aemeasurable hmeas.aestronglyMeasurable
    _ = ∫ x, (ENNReal.ofReal (g x)).toReal • cis (-(t * e x)) ∂μ :=
      integral_withDensity_eq_integral_toReal_smul₀ hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := integral_congr_ae (hg₀.mono fun x hx => by
      simp only [ENNReal.toReal_ofReal hx, Complex.real_smul])

private theorem fieldOrbit_tendsto_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : X → ℝ} (he : Measurable e) (heac : μ.map e ≪ (volume : Measure ℝ))
    {g : X → ℝ} (hg : Integrable g μ) :
    Tendsto (fun t : ℝ => ∫ x, (g x : ℂ) * cis (-(t * e x)) ∂μ) (cocompact ℝ) (𝓝 0) := by
  let a (x : X) := max (g x) 0
  let b (x : X) := max (-g x) 0
  have hpart (x : X) : a x - b x = g x := by
    dsimp only [a, b]
    by_cases hx : 0 ≤ g x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · have hx' := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub, neg_neg]
  have ha := fieldOrbit_tendsto_nonneg he heac hg.pos_part (Eventually.of_forall fun x => le_max_right (g x) 0)
  have hb := fieldOrbit_tendsto_nonneg he heac hg.neg_part (Eventually.of_forall fun x => le_max_right (-g x) 0)
  have h := ha.sub hb
  simp only [sub_zero] at h
  refine h.congr fun t => ?_
  have ha' : Integrable (fun x => (a x : ℂ)) μ := Complex.ofRealCLM.integrable_comp hg.pos_part
  have hb' : Integrable (fun x => (b x : ℂ)) μ := Complex.ofRealCLM.integrable_comp hg.neg_part
  change (∫ x, (a x : ℂ) * cis (-(t * e x)) ∂μ) -
    (∫ x, (b x : ℂ) * cis (-(t * e x)) ∂μ) = _
  rw [← integral_sub (fieldOrbit_integrable_phase he ha' t) (fieldOrbit_integrable_phase he hb' t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (a x : ℂ) * cis (-(t * e x)) - (b x : ℂ) * cis (-(t * e x)) =
    (g x : ℂ) * cis (-(t * e x))
  rw [← sub_mul, ← Complex.ofReal_sub, hpart]

/-- Decay on any chart whose phase has an absolutely continuous law. -/
theorem fieldOrbit_tendsto_of_ac {X : Type*} [MeasurableSpace X] {μ : Measure X} {e : X → ℝ}
    (he : Measurable e) (hac : μ.map e ≪ (volume : Measure ℝ)) (f : X → ℂ) (hf : Integrable f μ) :
    Tendsto (fun t : ℝ => ∫ l, f l * cis (-(t * e l)) ∂μ) (cocompact ℝ) (𝓝 0) := by
  let a (l : X) := (f l).re
  let b (l : X) := (f l).im
  have ha : Integrable a μ := Complex.reCLM.integrable_comp hf
  have hb : Integrable b μ := Complex.imCLM.integrable_comp hf
  have hr := fieldOrbit_tendsto_real he hac ha
  have hi := fieldOrbit_tendsto_real he hac hb
  have h := hr.add (hi.const_mul Complex.I)
  simp only [mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  have ha' : Integrable (fun l => (a l : ℂ)) μ := Complex.ofRealCLM.integrable_comp ha
  have hb' : Integrable (fun l => (b l : ℂ)) μ := Complex.ofRealCLM.integrable_comp hb
  rw [← integral_const_mul, ← integral_add (fieldOrbit_integrable_phase he ha' t)
    ((fieldOrbit_integrable_phase he hb' t).const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  change (a l : ℂ) * cis (-(t * e l)) + Complex.I * ((b l : ℂ) * cis (-(t * e l))) = _
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]

/-- A nonzero strict phase derivative along a measure-preserving angular
orbit gives decay for every integrable angular amplitude. -/
theorem fieldOrbit_tendsto (R : ℝ → Angle → Angle) (hm : Measurable (Function.uncurry R))
    (hR : ∀ t, MeasurePreserving (R t) phaseTwo phaseTwo)
    (ha : ∀ s t l, R (s+t) l = R s (R t l))
    (e : Angle → ℝ) (he : Measurable e)
    (hd : ∀ᵐ l ∂phaseTwo, ∃ d : ℝ, d ≠ 0 ∧ HasStrictDerivAt (fun s => e (R s l)) d 0)
    (f : Angle → ℂ) (hf : Integrable f phaseTwo) :
    Tendsto (fun t : ℝ => ∫ l, f l * cis (-(t * e l)) ∂phaseTwo) (cocompact ℝ) (𝓝 0) :=
  fieldOrbit_tendsto_of_ac he (fieldOrbit_map_absolutelyContinuous R hm hR ha e he hd) f hf

end QG.Scalar.Scattering
