import QG.Scalar.Fields.SplitStress.LabSplitTime
import QG.Boson.Removal.Pair.Plane
import QG.Boson.Labels

/-! The finite-stage Fubini identity for the two laboratory pairings. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson.Removal
open Boson.Labels (transformSchwartz transformSchwartz_apply)
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false

/-- Scalar component of the finite-stage laboratory amplitude. -/
def labSplitScalarAmplitude (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (a k : Space3) : ℂ :=
  amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i) k sc

/-- A creation leg uses the laboratory amplitude directly. An annihilation
leg uses its conjugate. The incident amplitude uses the opposite flag. -/
def labSplitLegConj (creation : Bool) (z : ℂ) : ℂ :=
  if creation then z else conj z

/-- Angular-frequency sign for each pairing. -/
def labSplitLegSign (creation : Bool) : ℝ :=
  if creation then 1 else -1

/-- The scalar pairing with the incident free flight in its prescribed slot. -/
def labSplitFlightPair (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (creation : Bool) (f : Amp) (s : ℝ) (a : Space3) : ℂ :=
  let A := amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i)
  if creation then pairAmp (freeFlight s f) A else pairAmp A (freeFlight s f)

private theorem scalarAmplitude_norm (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (a k : Space3) :
    ‖labSplitScalarAmplitude c R h n i a k‖ = ‖labSplitScalarAmplitude c R h n i 0 k‖ := by
  simp only [labSplitScalarAmplitude, labSplitBumpAxes_amplitude, norm_mul,
    labSplitTranslationPhase_norm, mul_one]

private theorem scalarAmplitude_measurable (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) :
    Measurable (fun p : Space3 × Space3 => labSplitScalarAmplitude c R h n i p.1 p.2) := by
  have hPhase : Continuous (fun p : Space3 × Space3 => labSplitTranslationPhase p.2 p.1) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))
  have hProfile : Continuous (fun k : Space3 => transform R.u (((n + 1 : ℝ)⁻¹) • k)) := by
    simp_rw [← transformSchwartz_apply]
    exact (transformSchwartz R.u).continuous.comp (by fun_prop)
  simp only [labSplitScalarAmplitude, labSplitBumpAxes_amplitude]
  exact (((labSplitY_measurable c h i sc).comp measurable_snd).mul hPhase.measurable).mul
    (hProfile.measurable.comp measurable_snd)

private theorem legConj_norm (e : Bool) (z : ℂ) : ‖labSplitLegConj e z‖ = ‖z‖ := by
  cases e <;> simp [labSplitLegConj]

private theorem legConj_continuous (e : Bool) : Continuous (labSplitLegConj e) := by
  cases e
  · exact Complex.continuous_conj
  · exact continuous_id

private def flightPhase (ω s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(ω * s) : ℂ))

private theorem flightPhase_norm (ω s : ℝ) : ‖flightPhase ω s‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private def flightLeg (c : Constants) (R : Smoothing) (h : Mat3) (n : ℕ) (i : Index)
    (e : Bool) (f : Amp) (s : ℝ) (a k : Space3) : ℂ :=
  labSplitLegConj e (labSplitScalarAmplitude c R h n i a k) *
    flightPhase (labSplitLegSign e * ‖k‖) s * labSplitLegConj (!e) (f k sc)

private theorem flightPair_integral (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (e : Bool) (f : Amp) (s : ℝ) (a : Space3) :
    labSplitFlightPair c R h n i e f s a = ∫ k, flightLeg c R h n i e f s a k := by
  classical
  have hOff (k : Space3) (b : Component) (hb : b ≠ sc) :
      amplitude c.hbar (labSplitAxes c h (labSplitBump R n a) i) k b = 0 := by
    rw [labSplitAxes_amplitude]
    cases b with
    | inl b => simp [labSplitY]
    | inr b => exact (hb (by cases b; rfl)).elim
  have hConj (k : Space3) :
      conj (Complex.exp (-Complex.I * (↑(s * ‖k‖) : ℂ))) = flightPhase ‖k‖ s := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_I, mul_comm s]
  cases e
  · simp only [labSplitFlightPair, Bool.false_eq_true, ite_false, pairAmp]
    apply integral_congr_ae (ae_of_all _ fun k => ?_)
    rw [Finset.sum_eq_single sc]
    · simp only [flightLeg, labSplitLegConj, labSplitLegSign, flightPhase, labSplitScalarAmplitude,
        Bool.false_eq_true, ite_false, Bool.not_false, ite_true, freeFlight, neg_one_mul,
        Complex.ofReal_mul, Complex.ofReal_neg]
      rw [show -Complex.I * ((s : ℂ) * ↑‖k‖) =
        Complex.I * (-↑‖k‖ * (s : ℂ)) by ring]
      ring
    · intro b _ hb
      simp [hOff k b hb]
    · simp
  · simp only [labSplitFlightPair, ite_true, pairAmp]
    apply integral_congr_ae (ae_of_all _ fun k => ?_)
    rw [Finset.sum_eq_single sc]
    · simp only [flightLeg, labSplitLegConj, labSplitLegSign, labSplitScalarAmplitude,
        ite_true, Bool.not_true, Bool.false_eq_true, ite_false, freeFlight, map_mul, hConj, one_mul]
      ring
    · intro b _ hb
      simp [hOff k b hb]
    · simp

private theorem flightLeg_aestronglyMeasurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : Constants) (R : Smoothing) (h : Mat3) (n : ℕ) (i : Index) (e : Bool)
    {f : Amp} {s : X → ℝ} {a k : X → Space3} (hs : Measurable s)
    (ha : Measurable a) (hk : Measurable k)
    (hf : AEStronglyMeasurable (fun x => f (k x) sc) μ) :
    AEStronglyMeasurable (fun x => flightLeg c R h n i e f (s x) (a x) (k x)) μ := by
  have hA := (scalarAmplitude_measurable c R h n i).comp (ha.prodMk hk)
  have hPhase : Measurable (fun x => flightPhase (labSplitLegSign e * ‖k x‖) (s x)) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hk.norm).mul hs)))
  exact (((legConj_continuous e).measurable.comp hA).aestronglyMeasurable.mul
    hPhase.aestronglyMeasurable).mul ((legConj_continuous (!e)).comp_aestronglyMeasurable hf)

private def legEnvelope (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (f : Amp) (k : Space3) : ℝ :=
  ‖labSplitScalarAmplitude c R h n i 0 k‖ * ‖f k sc‖

private theorem legEnvelope_integrable (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) {f : Amp} (hf : Amplitude f) :
    Integrable (legEnvelope c R h n i f) := by
  have hA : MemLp (labSplitScalarAmplitude c R h n i 0) 2 volume :=
    (Boson.amplitude_valid c.quantum (labSplitAxes c h (labSplitBump R n 0) i)).1 sc
  exact hA.norm.integrable_mul (hf.1 sc).norm

private theorem flightLeg_norm (c : Constants) (R : Smoothing) (h : Mat3)
    (n : ℕ) (i : Index) (e : Bool) (f : Amp) (s : ℝ) (a k : Space3) :
    ‖flightLeg c R h n i e f s a k‖ = legEnvelope c R h n i f k := by
  simp only [flightLeg, legEnvelope, norm_mul, legConj_norm, flightPhase_norm, mul_one,
    scalarAmplitude_norm]

/-- The weighted product of the two physical pairings is absolutely integrable
on time and space. Its momentum-pair representation is absolutely integrable
and has the sum of the signed radial frequencies. -/
theorem labSplitFlightPair_fubini (c : Constants) (R : Smoothing) (h : Mat3)
    {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (n : ℕ) (i j : Index)
    (e e' : Bool) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P (p : ℝ × Space3) := (timeBump R ρ p.1 : ℂ) * (centerBump R ρ r p.2 : ℂ) *
      labSplitFlightPair c R h n i e f p.1 p.2 * labSplitFlightPair c R h n j e' g p.1 p.2
    let Q (q : MomentumPair) :=
      ((∫ a, (centerBump R ρ r a : ℂ) * labSplitLegConj e (labSplitScalarAmplitude c R h n i a q.1) *
          labSplitLegConj e' (labSplitScalarAmplitude c R h n j a q.2)) *
        labSplitTimeFactor R ρ (labSplitLegSign e * ‖q.1‖ + labSplitLegSign e' * ‖q.2‖)) *
        (labSplitLegConj (!e) (f q.1 sc) * labSplitLegConj (!e') (g q.2 sc))
    Integrable P ∧ Integrable Q ∧ (∫ p, P p) = ∫ q, Q q := by
  intro P Q
  let T (s : ℝ) := (timeBump R ρ s : ℂ)
  let C (a : Space3) := (centerBump R ρ r a : ℂ)
  let L := flightLeg c R h n i e f
  let L' := flightLeg c R h n j e' g
  let K (z : (ℝ × Space3) × MomentumPair) :=
    (T z.1.1 * C z.1.2) * (L z.1.1 z.1.2 z.2.1 * L' z.1.1 z.1.2 z.2.2)
  have hT : Integrable T := by
    simpa [T] using labSplitTimeFactor_integrable R hρ 0
  have hCenter : (fun a => labSplitSpace R ρ hρ r a) = centerBump R ρ r :=
    funext (labSplit_centerFormula R hρ r)
  have hC : Integrable C := by
    dsimp only [C]
    rw [← hCenter]
    exact Complex.ofRealCLM.integrable_comp ((labSplitSpace R ρ hρ r).integrable (μ := volume))
  have hWeight : Integrable (fun p : ℝ × Space3 => T p.1 * C p.2) := by
    rw [Measure.volume_eq_prod]
    exact hT.mul_prod hC
  have hEnvelope : Integrable (fun q : MomentumPair =>
      legEnvelope c R h n i f q.1 * legEnvelope c R h n j g q.2) := by
    rw [Measure.volume_eq_prod]
    exact (legEnvelope_integrable c R h n i hf).mul_prod (legEnvelope_integrable c R h n j hg)
  have hFirst : AEStronglyMeasurable (fun q : MomentumPair => f q.1 sc) volume := by
    rw [Measure.volume_eq_prod]
    exact (hf.1 sc).aestronglyMeasurable.comp_fst
  have hSecond : AEStronglyMeasurable (fun q : MomentumPair => g q.2 sc) volume := by
    rw [Measure.volume_eq_prod]
    exact (hg.1 sc).aestronglyMeasurable.comp_snd
  have hK : Integrable K ((volume : Measure (ℝ × Space3)).prod (volume : Measure MomentumPair)) := by
    refine (hWeight.norm.mul_prod hEnvelope).mono' ?_ (ae_of_all _ fun z => ?_)
    · have hs := measurable_fst.comp
          (measurable_fst : Measurable (Prod.fst : (ℝ × Space3) × MomentumPair → ℝ × Space3))
      have ha := measurable_snd.comp
          (measurable_fst : Measurable (Prod.fst : (ℝ × Space3) × MomentumPair → ℝ × Space3))
      have hk := measurable_fst.comp
          (measurable_snd : Measurable (Prod.snd : (ℝ × Space3) × MomentumPair → MomentumPair))
      have hl := measurable_snd.comp
          (measurable_snd : Measurable (Prod.snd : (ℝ × Space3) × MomentumPair → MomentumPair))
      exact hWeight.aestronglyMeasurable.comp_fst.mul
        ((flightLeg_aestronglyMeasurable c R h n i e hs ha hk hFirst.comp_snd).mul
          (flightLeg_aestronglyMeasurable c R h n j e' hs ha hl hSecond.comp_snd))
    · simp only [K, L, L', norm_mul, flightLeg_norm, le_refl]
  have hP (p : ℝ × Space3) : (∫ q : MomentumPair, K (p, q)) = P p := by
    change (∫ q : MomentumPair, (T p.1 * C p.2) * (L p.1 p.2 q.1 * L' p.1 p.2 q.2)) = _
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
    simp only [P, T, C, L, L', flightPair_integral, mul_assoc]
  have hQ (q : MomentumPair) : (∫ p : ℝ × Space3, K (p, q)) = Q q := by
    let ω := labSplitLegSign e * ‖q.1‖ + labSplitLegSign e' * ‖q.2‖
    let space (a : Space3) := C a * labSplitLegConj e (labSplitScalarAmplitude c R h n i a q.1) *
      labSplitLegConj e' (labSplitScalarAmplitude c R h n j a q.2)
    let incident := labSplitLegConj (!e) (f q.1 sc) * labSplitLegConj (!e') (g q.2 sc)
    have hFactor (p : ℝ × Space3) :
        K (p, q) = ((T p.1 * flightPhase ω p.1) * space p.2) * incident := by
      have hPhase : flightPhase ω p.1 =
          flightPhase (labSplitLegSign e * ‖q.1‖) p.1 *
          flightPhase (labSplitLegSign e' * ‖q.2‖) p.1 := by
        simp only [ω, flightPhase, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
      rw [hPhase]
      dsimp only [K, L, L', flightLeg, space, incident]
      ring
    simp_rw [hFactor]
    rw [integral_mul_const, Measure.volume_eq_prod,
      integral_prod_mul (fun s => T s * flightPhase ω s) space]
    change ((labSplitTimeFactor R ρ ω) * (∫ a, space a)) * incident =
      ((∫ a, space a) * labSplitTimeFactor R ρ ω) * incident
    rw [mul_comm (labSplitTimeFactor R ρ ω)]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hP] using hK.integral_prod_left
  · simpa only [hQ] using hK.integral_prod_right
  · calc
      (∫ p, P p) = ∫ z, K z ∂(volume : Measure (ℝ × Space3)).prod volume := by
        rw [integral_prod _ hK]
        simp only [hP]
      _ = ∫ q, Q q := by
        rw [integral_prod_symm _ hK]
        simp only [hQ]

end QG.Scalar.Fields
