import QG.Scalar.Fields.SplitStress.LabSplitSingleAverage
import QG.Scalar.Fields.SplitStress.LabSplitWickDom
import QG.Boson.PlaneSquare

/-! The single open contraction commutes with the physical time and centre averages. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (timeBump centerBump)
open private flightPhase flightPhase_norm from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private centerPhase_integral from QG.Scalar.Fields.SplitStress.LabSplitPhases
open private tensor_mem from QG.Boson.PlaneSquare

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The finite laboratory contraction evaluated on the free incident flight. -/
def labSplitSingleFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s : Spins 3) (e b : Bool) (R : Smoothing) (n : ℕ)
    (f g : Amp) (p : ℝ × Space3) : ℂ :=
  ∫ q : MomentumPair,
    (labSplitWickMode c K h j s (transform (labSplitBump R n p.2)) e b q *
      labSplitLegConj (!b) (amplitude c.hbar (labSplitAxes c h (labSplitBump R n p.2) i) q.2 (s 2))) *
      (if e then conj (freeFlight p.1 f q.1 (s 1)) else freeFlight p.1 g q.1 (s 1))

private theorem singleFlight_phase (e : Bool) (f g : Amp) (t : ℝ) (k : Space3) (i : Component) :
    (if e then conj (freeFlight t f k i) else freeFlight t g k i) =
      flightPhase (labSplitLegSign e * ‖k‖) t * (if e then conj (f k i) else g k i) := by
  cases e
  · simp only [Bool.false_eq_true, ite_false, freeFlight, labSplitLegSign, flightPhase, neg_one_mul,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 2
    ring
  · simp only [ite_true, freeFlight, labSplitLegSign, one_mul, flightPhase, map_mul,
      ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [mul_comm t ‖k‖]

/-- Absolute integrability permits both changes in integration order. After
these changes, the translated axis cancels the partner's spatial phase,
leaving exactly the physical time and centre factors on the open momentum. -/
theorem labSplitSingle_fubini {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing)
    {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (h : Mat3) (hh : h.PosDef)
    (hClose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    (i j : Index) (s : Spins 3) (e b : Bool) (n : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    let P (p : ℝ × Space3) := ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      labSplitSingleFlight c K h i j s e b R n f g p
    Integrable P ∧
      (∫ p, P p) = ∫ k, labSplitSingleAverage c K h i j s e b R ρ r (labSplitProbeProfile R n) k *
        (if e then conj (f k (s 1)) else g k (s 1)) := by
  intro P
  let probe := labSplitProbeProfile R n
  let mode := labSplitSingleMode c K h i j s e b probe
  let wick := labSplitWickMode c K h j s probe e b
  let axis (l : Space3) := labSplitLegConj (!b)
    (amplitude c.hbar (labSplitAxes c h (labSplitBump R n 0) i) l (s 2))
  let incident (k : Space3) : ℂ := if e then conj (f k (s 1)) else g k (s 1)
  let Z (q : MomentumPair) := mode q * incident q.1
  have hIncident : MemLp incident 2 volume := by
    cases e
    · exact hg.1 (s 1)
    · exact (hf.1 (s 1)).star
  have hAxis : MemLp axis 2 volume := by
    have ha := (amplitude_valid c.quantum (labSplitAxes c h (labSplitBump R n 0) i)).1 (s 2)
    cases b
    · exact ha
    · exact ha.star
  obtain ⟨_, _, hDom⟩ := labSplitWickMode_weighted_tendsto (c := c) hC hlog hzero hK
  have hWeight (q : MomentumPair) : |(1 : ℝ)| ≤ removalWeight q.1 * removalWeight q.2 := by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hWick, _, _⟩ := hDom R h hh hClose j s e b (w := fun _ => 1) measurable_const hWeight
  have hW : MemLp wick 2 volume := by
    simpa only [Complex.ofReal_one, one_mul] using hWick n
  have hTensor : MemLp (fun q : MomentumPair => incident q.1 * axis q.2) 2 volume :=
    tensor_mem hIncident hAxis
  have hZ : Integrable Z volume := by
    have hm (q : MomentumPair) : Z q = wick q * (incident q.1 * axis q.2) := by
      simp only [Z, mode, labSplitSingleMode, wick, axis, labSplitBumpAxes_amplitude,
        labSplitTranslationPhase, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one, probe, labSplitProbeProfile]
      ring
    rw [show Z = (fun q => wick q * (incident q.1 * axis q.2)) from funext hm]
    exact hW.integrable_mul hTensor
  let T (t : ℝ) := (timeBump R ρ t : ℂ)
  let B (a : Space3) := (centerBump R ρ r a : ℂ)
  let W (p : ℝ × Space3) := T p.1 * B p.2
  let ω (k : Space3) := labSplitLegSign e * ‖k‖
  let m (k : Space3) := -(reflectLeg e k)
  let F (z : (ℝ × Space3) × MomentumPair) := flightPhase (ω z.2.1) z.1.1
  let A (z : (ℝ × Space3) × MomentumPair) := labSplitTranslationPhase (m z.2.1) z.1.2
  let J (z : (ℝ × Space3) × MomentumPair) := (W z.1 * (F z * A z)) * Z z.2
  have hT : Integrable T := by
    simpa [T] using labSplitTimeFactor_integrable R hρ 0
  have hB : Integrable B := by
    dsimp only [B]
    rw [← funext (labSplit_centerFormula R hρ r)]
    exact Complex.ofRealCLM.integrable_comp ((labSplitSpace R ρ hρ r).integrable (μ := volume))
  have hWint : Integrable W := by
    rw [Measure.volume_eq_prod]
    exact hT.mul_prod hB
  have ht : Measurable (fun z : (ℝ × Space3) × MomentumPair => z.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun z : (ℝ × Space3) × MomentumPair => z.1.2) :=
    measurable_snd.comp measurable_fst
  have hk : Measurable (fun z : (ℝ × Space3) × MomentumPair => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hF : Measurable F :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hk.norm).mul ht)))
  have hA : Measurable A := by
    have hm : Measurable m := (reflectLeg e).measurable.neg
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hm.comp hk).inner ha)))
  have hJ : Integrable J ((volume : Measure (ℝ × Space3)).prod (volume : Measure MomentumPair)) := by
    refine (hWint.norm.mul_prod hZ.norm).mono'
      ((hWint.aestronglyMeasurable.comp_fst.mul (hF.mul hA).aestronglyMeasurable).mul
        hZ.aestronglyMeasurable.comp_snd) (ae_of_all _ fun z => ?_)
    simp only [J, norm_mul, F, A, flightPhase_norm, labSplitTranslationPhase_norm, mul_one, le_refl]
  have hP (p : ℝ × Space3) : (∫ q : MomentumPair, J (p, q)) = P p := by
    dsimp only [P, labSplitSingleFlight]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    rcases q with ⟨k, l⟩
    dsimp only
    rw [labSplitSingleMode_phase, singleFlight_phase, Complex.ofReal_mul]
    dsimp only [J, W, F, A, T, B, ω, m, Z, mode, probe, incident]
    ring
  let avg (k : Space3) := labSplitTimeFactor R ρ (ω k) * labSplitCenterFactor R ρ r (m k)
  let Q (q : MomentumPair) := avg q.1 * Z q
  have hQ (q : MomentumPair) : (∫ p : ℝ × Space3, J (p, q)) = Q q := by
    let τ (t : ℝ) := T t * flightPhase (ω q.1) t
    let σ (a : Space3) := B a * labSplitTranslationPhase (m q.1) a
    have hFactor (p : ℝ × Space3) : J (p, q) = (τ p.1 * σ p.2) * Z q := by
      dsimp only [J, W, F, A, τ, σ]
      ring
    simp_rw [hFactor]
    rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul τ σ]
    change (labSplitTimeFactor R ρ (ω q.1) *
      (∫ a, (centerBump R ρ r a : ℂ) * labSplitTranslationPhase (m q.1) a)) * Z q = _
    rw [centerPhase_integral R hρ]
    rfl
  have hQI : Integrable Q ((volume : Measure Space3).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [hQ] using hJ.integral_prod_right
  refine ⟨by simpa only [hP] using hJ.integral_prod_left, ?_⟩
  calc
    (∫ p, P p) = ∫ z, J z ∂(volume : Measure (ℝ × Space3)).prod volume := by
      rw [integral_prod _ hJ]
      simp only [hP]
    _ = ∫ q, Q q := by
      rw [integral_prod_symm _ hJ]
      simp only [hQ]
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod _ hQI]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change (∫ l, avg k * (mode (k, l) * incident k)) = _
      rw [integral_const_mul, integral_mul_const]
      dsimp only [avg, ω, m, mode, incident, probe, labSplitSingleOpen, labSplitSingleAverage]
      ring

end QG.Scalar.Fields
