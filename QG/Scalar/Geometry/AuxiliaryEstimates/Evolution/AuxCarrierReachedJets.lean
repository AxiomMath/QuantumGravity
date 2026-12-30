import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetFourier
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetTame

/-! Ordered physical jets of a reached rate with finite angular support. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private fourier_carrierPhase from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierJetFourier

private local instance carrierReachedJetPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private def envelopeDerivative (ε : ℝ) (i : Index) (f : ModeDensity) : ModeDensity :=
  fun l k => cylinderEnvelopeEnergySymbol ε (some i) (l,k) * f l k

private theorem envelopeDerivative_ang (ε : ℝ) (f : ModeDensity) (l : ℤ) (k : Space3) :
    envelopeDerivative ε 0 f l k = Complex.I * (l : ℂ) * f l k := rfl

private theorem envelopeDerivative_space (ε : ℝ) (i : Axis) (f : ModeDensity) :
    envelopeDerivative ε i.succ f = fun l k => (ε : ℂ) * phaseModeDerivative 0 i f l k := by
  funext l k
  simp only [envelopeDerivative, cylinderEnvelopeEnergySymbol, Option.elim_some, Fin.cases_succ,
    cylinderEnvelopeSymbol, phaseModeDerivative]
  rw [mul_assoc]

private theorem carrierPhaseReadout_mul_mode (J : Finset ℤ) (a : ℤ → ℂ) (f : ModeDensity)
    (θ : CarrierPhase) (x : Space3) :
    carrierPhaseReadout J (fun l k => a l * f l k) θ x =
      ∑ l ∈ J, ((auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l) * (a l * fourier l θ) := by
  unfold carrierPhaseReadout
  apply Finset.sum_congr rfl
  intro l _
  have h : auxFourierMode 0 (fun l k => a l * f l k) 0 x l = a l * auxFourierMode 0 f 0 x l := by
    unfold auxFourierMode
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun k => by ring
  rw [h]
  ring

private theorem hasDerivAt_cis_linear (l : ℤ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => cis ((l : ℝ) * x)) (Complex.I * (l : ℂ) * cis ((l : ℝ) * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (l : ℝ)).ofReal_comp.const_mul Complex.I
  have hc := h.cexp
  convert hc using 1
  · rfl
  · simp only [cis, id_eq, mul_one]
    push_cast
    ring

private theorem hasDerivAt_carrierPhaseReadout_angular (J : Finset ℤ) (ε : ℝ)
    (f : ModeDensity) (t : ℝ) (x : Space3) :
    HasDerivAt (fun r : ℝ => (carrierPhaseReadout J f (r : CarrierPhase) x).re)
      (carrierPhaseReadout J (envelopeDerivative ε 0 f) (t : CarrierPhase) x).re t := by
  let A (l : ℤ) := (auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l
  have h := HasDerivAt.fun_sum (u := J) (fun l _ => (hasDerivAt_cis_linear l t).const_mul (A l))
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun r : ℝ => (∑ l ∈ J, A l * cis ((l : ℝ) * r)).re)
    (∑ l ∈ J, A l * (Complex.I * (l : ℂ) * cis ((l : ℝ) * t))).re t at hre
  have hfun : (fun r : ℝ => (carrierPhaseReadout J f (r : CarrierPhase) x).re) =
      fun r => (∑ l ∈ J, A l * cis ((l : ℝ) * r)).re := by
    funext r
    simp only [carrierPhaseReadout, A, fourier_carrierPhase]
  rw [hfun, show envelopeDerivative ε 0 f = fun (l : ℤ) k => (Complex.I * (l : ℂ)) * f l k by rfl,
    carrierPhaseReadout_mul_mode]
  simpa only [fourier_carrierPhase, A, mul_assoc] using hre

private theorem hasLineDerivAt_carrierPhaseReadout_space (J : Finset ℤ) (ε : ℝ)
    (f : ModeDensity) (hJ : ∀ l ∉ J, f l = 0) (hf : ∀ l, Measurable (f l))
    (h : modeSourceNorm 1 1 f < ∞) (θ : CarrierPhase) (x : Space3) (i : Axis) :
    HasLineDerivAt ℝ (fun y => (carrierPhaseReadout J f θ y).re)
      (carrierPhaseReadout J (envelopeDerivative ε i.succ f) θ x).re x (ε • axis i) := by
  obtain ⟨t,rfl⟩ := (QuotientAddGroup.mk_surjective : Function.Surjective ((↑) : ℝ → CarrierPhase)) θ
  have hi : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure := by
    simpa [weightedMode, auxModeWeight] using modeIntegrable_phaseFrequency hf
      ((modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 f).trans_lt h)
  have hm := phaseFrequency_firstMoment 0 hf h
  have hF := ((contDiff_one_evalMode 0 t hf hi hm).differentiable one_ne_zero x).hasFDerivAt
  have hline := Complex.reCLM.hasFDerivAt.comp x hF |>.hasLineDerivAt (v := ε • axis i)
  have hgrad : Complex.reCLM (fderiv ℝ (evalMode 0 f t) x (ε • axis i)) =
      (carrierPhaseReadout J (envelopeDerivative ε i.succ f) (t : CarrierPhase) x).re := by
    rw [map_smul, fderiv_evalMode_apply_axis 0 t x i hf hi hm, envelopeDerivative_space]
    have hdJ : ∀ l ∉ J, phaseModeDerivative 0 i f l = 0 := by
      intro l hl
      funext k
      simp [phaseModeDerivative, hJ l hl]
    have hd : carrierPhaseReadout J (fun l k => (ε : ℂ) * phaseModeDerivative 0 i f l k)
          (t : CarrierPhase) x = ε • carrierPhaseReadout J (phaseModeDerivative 0 i f) (t : CarrierPhase) x := by
      rw [carrierPhaseReadout_mul_mode J (fun _ => ε)]
      simp only [carrierPhaseReadout, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hd, carrierPhaseReadout_coe_eq_evalMode J _ hdJ]
    rfl
  rw [show (fun y => (carrierPhaseReadout J f (t : CarrierPhase) y).re) =
    (fun y => Complex.reCLM (evalMode 0 f t y)) from
      funext fun y => congrArg Complex.re (carrierPhaseReadout_coe_eq_evalMode J f hJ t y)]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hgrad] using hline

/-- Each physical ordered jet reads the corresponding cylindrical
Fourier multiplier, with the spatial directions rescaled by ε. -/
def carrierReachedOrderedJet (J : Finset ℤ) (ε : ℝ) (f : ModeDensity) : CarrierOrderedJet :=
  fun _ I p => (carrierPhaseReadout J (cylinderEnvelopeDifferentiated ε (fun j => some (I j)) f) p.1 p.2).re

private theorem envelopeDerivative_orderedJet {d : ℕ} (ε : ℝ) (i : Index)
    (I : Fin d → Index) (f : ModeDensity) :
    envelopeDerivative ε i (cylinderEnvelopeDifferentiated ε (fun j => some (I j)) f) =
      cylinderEnvelopeDifferentiated ε (fun j => some ((Fin.cons i I : Fin (d+1) → Index) j)) f := by
  funext l k
  simp only [envelopeDerivative, cylinderEnvelopeDifferentiated, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, mul_assoc]

private theorem envelopeDerivative_orderedJet_support (J : Finset ℤ) {d : ℕ} (ε : ℝ)
    (I : Fin d → Index) (f : ModeDensity) (hJ : ∀ l ∉ J, f l = 0) :
    ∀ l ∉ J, cylinderEnvelopeDifferentiated ε (fun j => some (I j)) f l = 0 := by
  intro l hl
  funext k
  simp [cylinderEnvelopeDifferentiated, hJ l hl]

private theorem exists_integrable_carrierReachedJet_mode (J : Finset ℤ) (f : ModeDensity)
    (h : modeSourceNorm 1 1 f < ∞) :
    ∀ l ∈ J, Integrable (f l) volume := by
  have h₀ := (modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 f).trans_lt h
  intro l _
  have hprice := (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 f l) 1 volume) l).trans_lt h₀
  have hw : weightedMode 0 f l = f l := by
    funext k
    simp [weightedMode, auxModeWeight]
  rw [hw] at hprice
  exact memLp_one_iff_integrable.mp hprice

set_option maxHeartbeats 1100000 in
/-- The concrete Fourier jets satisfy the required adjacent derivative
identities used by the physical tame product. The moment premises ensure
differentiability and do not enter the interpolation constant. -/
theorem carrierReachedOrderedJet_compatible (J : Finset ℤ) (ε : ℝ) (f : ModeDensity)
    (hJ : ∀ l ∉ J, f l = 0) (hf : ∀ l, Measurable (f l)) (m : ℕ)
    (h : ∀ d ≤ m, ∀ I : Fin d → Index,
      modeSourceNorm 1 1 (cylinderEnvelopeDifferentiated ε (fun j => some (I j)) f) < ∞) :
    CarrierOrderedJetCompatible (carrierReachedOrderedJet J ε f) m := by
  intro n hn I
  let g := cylinderEnvelopeDifferentiated ε (fun j => some (Fin.tail I j)) f
  let dg := cylinderEnvelopeDifferentiated ε (fun j => some (I j)) f
  let ddg := cylinderEnvelopeDifferentiated ε (fun j => some ((Fin.cons (I 0) I : Fin (n+2) → Index) j)) f
  have he : envelopeDerivative ε (I 0) g = dg := by
    rw [show g = cylinderEnvelopeDifferentiated ε (fun j => some (Fin.tail I j)) f from rfl,
      envelopeDerivative_orderedJet, Fin.cons_self_tail]
  have hde : envelopeDerivative ε (I 0) dg = ddg := envelopeDerivative_orderedJet ε (I 0) I f
  by_cases hzero : I 0 = 0
  · right
    constructor
    · intro x t
      have hu := hasDerivAt_carrierPhaseReadout_angular J ε g t x
      rw [← hzero, he] at hu
      exact hu
    · refine ⟨fun x t => ?_, fun x => ?_⟩
      · have hv := hasDerivAt_carrierPhaseReadout_angular J ε dg t x
        rw [← hzero, hde] at hv
        exact hv
      · have hdd := continuous_carrierPhaseReadout J ddg
          (exists_integrable_carrierReachedJet_mode J ddg (h _ hn _))
        exact Complex.continuous_re.comp (hdd.comp (continuous_id.prodMk continuous_const))
  · obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero hzero
    left
    refine ⟨ε • axis i, fun θ x => ?_, fun θ x => ?_⟩
    · have hu := hasLineDerivAt_carrierPhaseReadout_space J ε g
        (envelopeDerivative_orderedJet_support J ε (Fin.tail I) f hJ)
        (cylinderEnvelopeDifferentiated_measurable ε _ hf) (h _ (by omega) _) θ x i
      rw [hi, he] at hu
      exact hu
    · have hv := hasLineDerivAt_carrierPhaseReadout_space J ε dg
        (envelopeDerivative_orderedJet_support J ε I f hJ)
        (cylinderEnvelopeDifferentiated_measurable ε _ hf) (h _ (by omega) _) θ x i
      rw [hi, hde] at hv
      exact hv

end QG.Scalar.Geometry.AuxiliaryPrice
