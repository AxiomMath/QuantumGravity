import QG.Scalar.Fields.SplitStress.LabSplitWickContract
import QG.Scalar.Fields.SplitStress.LabSplitSingleFubini

/-! The time and centre average of a contracted Wick pair on two free flights. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (timeBump centerBump)
open private wickContractIntegrand from QG.Scalar.Fields.SplitStress.LabSplitWickContract
open private singleFlight_phase from QG.Scalar.Fields.SplitStress.LabSplitSingleFubini
open private flightPhase flightPhase_norm from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private centerPhase_integral translationPhase_add from QG.Scalar.Fields.SplitStress.LabSplitPhases
open private tensor_mem from QG.Boson.PlaneSquare

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The contracted pair with the joint signed time and centre multipliers. -/
def labSplitContractAverage (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (R : Smoothing) (ρ : ℝ) (r : Space3)
    (g : Space3 → ℂ) (p : MomentumPair) : ℂ :=
  (labSplitTimeFactor R ρ (labSplitLegSign e * ‖p.1‖ + labSplitLegSign b * ‖p.2‖) *
    labSplitCenterFactor R ρ r (-(reflectLeg e p.1) - reflectLeg b p.2)) *
    labSplitWickContract c K h i j s t e b a g p

/-- The unaveraged finite contraction against the two incident free flights. -/
def labSplitContractFlight (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (R : Smoothing) (n : ℕ)
    (f g : Amp) (z : ℝ × Space3) : ℂ :=
  ∫ p : MomentumPair, labSplitWickContract c K h i j s t e b a (transform (labSplitBump R n z.2)) p *
    (if e then conj (freeFlight z.1 f p.1 (s 1)) else freeFlight z.1 g p.1 (s 1)) *
    (if b then conj (freeFlight z.1 f p.2 (t 1)) else freeFlight z.1 g p.2 (t 1))

/-- The two phases at the contracted momentum cancel before integration. -/
theorem labSplitWickContract_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (g : Space3 → ℂ) (p : MomentumPair)
    (r : Space3) :
    labSplitWickContract c K h i j s t e b a (fun k => labSplitTranslationPhase k r * g k) p =
      labSplitTranslationPhase (-(reflectLeg e p.1) - reflectLeg b p.2) r *
        labSplitWickContract c K h i j s t e b a g p := by
  unfold labSplitWickContract
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  have hReflect : reflectLeg a l + reflectLeg (!a) l = 0 := by
    cases a <;> simp [reflectLeg]
  have hCancel : (-(reflectLeg e p.1) - reflectLeg a l) +
      (-(reflectLeg b p.2) - reflectLeg (!a) l) = -(reflectLeg e p.1) - reflectLeg b p.2 := by
    calc
      _ = (-(reflectLeg e p.1) - reflectLeg b p.2) - (reflectLeg a l + reflectLeg (!a) l) := by abel
      _ = _ := by rw [hReflect, sub_zero]
  simp only [wickContractIntegrand, labSplitWickMode_phase]
  rw [← hCancel, translationPhase_add]
  ring

/-- The translated contraction and the two free flights retain only
the total signed open momentum and frequency in their phases. -/
theorem labSplitContractFlight_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (h : Mat3)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (R : Smoothing) (n : ℕ)
    (f g : Amp) (z : ℝ × Space3) :
    labSplitContractFlight c K h i j s t e b a R n f g z =
      ∫ p : MomentumPair,
        (Complex.exp (Complex.I * (↑((labSplitLegSign e * ‖p.1‖ +
          labSplitLegSign b * ‖p.2‖) * z.1) : ℂ)) *
          labSplitTranslationPhase (-(reflectLeg e p.1) - reflectLeg b p.2) z.2) *
        (labSplitWickContract c K h i j s t e b a (labSplitProbeProfile R n) p *
          ((if e then conj (f p.1 (s 1)) else g p.1 (s 1)) *
           (if b then conj (f p.2 (t 1)) else g p.2 (t 1)))) := by
  have hProfile : transform (labSplitBump R n z.2) =
      fun k => labSplitTranslationPhase k z.2 * labSplitProbeProfile R n k :=
    funext (labSplitBump_transform R n z.2)
  rw [labSplitContractFlight, hProfile]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [labSplitWickContract_phase, singleFlight_phase, singleFlight_phase]
  simp only [flightPhase, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Fubini on time, centre and the open momentum pair preserves the actual
free-flight pairing and places both physical averages in the pair kernel. -/
theorem labSplitContract_fubini {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0) (R : Smoothing)
    {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (h : Mat3) (hh : h.PosDef)
    (hClose : ∀ x y, |h x y - (1 : Mat3) x y| ≤ 3 / 16)
    (i j : Index) (s t : Spins 3) (e b a : Bool) (n : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    let P (z : ℝ × Space3) := ((timeBump R ρ z.1 * centerBump R ρ r z.2 : ℝ) : ℂ) *
      labSplitContractFlight c K h i j s t e b a R n f g z
    Integrable P ∧ (∫ z, P z) =
      ∫ p : MomentumPair,
        labSplitContractAverage c K h i j s t e b a R ρ r (labSplitProbeProfile R n) p *
          (if e then conj (f p.1 (s 1)) else g p.1 (s 1)) *
          (if b then conj (f p.2 (t 1)) else g p.2 (t 1)) := by
  intro P
  let probe := labSplitProbeProfile R n
  let mode := labSplitWickContract c K h i j s t e b a probe
  let left (k : Space3) : ℂ := if e then conj (f k (s 1)) else g k (s 1)
  let right (l : Space3) : ℂ := if b then conj (f l (t 1)) else g l (t 1)
  let Z (p : MomentumPair) := mode p * (left p.1 * right p.2)
  have hIncident (d : Bool) (u : Component) :
      MemLp (fun k => if d then conj (f k u) else g k u) 2 volume := by
    cases d
    · exact hg.1 u
    · exact (hf.1 u).star
  obtain ⟨D, hD, hBound⟩ := labSplitWickContract_bound (c := c) hC hlog hzero hK
  obtain ⟨hMode, hPrice⟩ := hBound h hh hClose i j s t e b a probe
    (labSplitProbeProfile_measurable R n)
    (fun k => labSplitFourierProfile_norm_le R (((n + 1 : ℝ)⁻¹) • k))
  have hMode₂ : MemLp mode 2 volume := by
    let ball := Metric.closedBall (0 : MomentumPair) 2
    have hBall : MemLp (ball.indicator (fun _ => D)) 2 volume :=
      memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet D
        (.inr measure_closedBall_lt_top.ne)
    refine hBall.mono' hMode.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ ball
    · rw [Set.indicator_of_mem hp]
      exact (hPrice p).2.2.1
    · have hz : mode p = 0 := by
        by_contra hn
        apply hp
        change p ∈ Metric.closedBall (0 : MomentumPair) 2
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
        exact (hPrice p).2.2.2 hn
      rw [hz, norm_zero, Set.indicator_of_notMem hp]
  have hZ : Integrable Z volume := hMode₂.integrable_mul
    (tensor_mem (hIncident e (s 1)) (hIncident b (t 1)))
  let T (u : ℝ) := (timeBump R ρ u : ℂ)
  let B (v : Space3) := (centerBump R ρ r v : ℂ)
  let W (z : ℝ × Space3) := T z.1 * B z.2
  let ω (p : MomentumPair) := labSplitLegSign e * ‖p.1‖ + labSplitLegSign b * ‖p.2‖
  let m (p : MomentumPair) := -(reflectLeg e p.1) - reflectLeg b p.2
  let F (q : (ℝ × Space3) × MomentumPair) := flightPhase (ω q.2) q.1.1
  let A (q : (ℝ × Space3) × MomentumPair) := labSplitTranslationPhase (m q.2) q.1.2
  let J (q : (ℝ × Space3) × MomentumPair) := (W q.1 * (F q * A q)) * Z q.2
  have hT : Integrable T := by
    simpa [T] using labSplitTimeFactor_integrable R hρ 0
  have hB : Integrable B := by
    dsimp only [B]
    rw [← funext (labSplit_centerFormula R hρ r)]
    exact Complex.ofRealCLM.integrable_comp ((labSplitSpace R ρ hρ r).integrable (μ := volume))
  have hW : Integrable W := by
    rw [Measure.volume_eq_prod]
    exact hT.mul_prod hB
  have ht : Measurable (fun q : (ℝ × Space3) × MomentumPair => q.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun q : (ℝ × Space3) × MomentumPair => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hω : Measurable ω :=
    (measurable_const.mul measurable_fst.norm).add (measurable_const.mul measurable_snd.norm)
  have hm : Measurable m :=
    ((reflectLeg e).measurable.comp measurable_fst).neg.sub
      ((reflectLeg b).measurable.comp measurable_snd)
  have hF : Measurable F :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hω.comp measurable_snd).mul ht)))
  have hA : Measurable A :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hm.comp measurable_snd).inner ha)))
  have hJ : Integrable J ((volume : Measure (ℝ × Space3)).prod (volume : Measure MomentumPair)) := by
    refine (hW.norm.mul_prod hZ.norm).mono'
      ((hW.aestronglyMeasurable.comp_fst.mul (hF.mul hA).aestronglyMeasurable).mul
        hZ.aestronglyMeasurable.comp_snd) (ae_of_all _ fun q => ?_)
    simp only [J, norm_mul, F, A, flightPhase_norm, labSplitTranslationPhase_norm, mul_one, le_refl]
  have hP (z : ℝ × Space3) : (∫ p : MomentumPair, J (z, p)) = P z := by
    dsimp only [P]
    rw [labSplitContractFlight_phase, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    rw [Complex.ofReal_mul]
    dsimp only [J, W, T, B, F, A, flightPhase, ω, m, Z, mode, probe, left, right]
    ring
  let Q (p : MomentumPair) :=
    labSplitContractAverage c K h i j s t e b a R ρ r probe p * left p.1 * right p.2
  have hQ (p : MomentumPair) : (∫ z : ℝ × Space3, J (z, p)) = Q p := by
    let τ (u : ℝ) := T u * flightPhase (ω p) u
    let σ (v : Space3) := B v * labSplitTranslationPhase (m p) v
    have hFactor (z : ℝ × Space3) : J (z, p) = (τ z.1 * σ z.2) * Z p := by
      dsimp only [J, W, F, A, τ, σ]
      ring
    simp_rw [hFactor]
    rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul τ σ]
    change (labSplitTimeFactor R ρ (ω p) *
      (∫ v, (centerBump R ρ r v : ℂ) * labSplitTranslationPhase (m p) v)) * Z p = _
    rw [centerPhase_integral R hρ]
    dsimp only [Q, labSplitContractAverage, labSplitCenterFactor, Z, mode, ω, m]
    ring
  refine ⟨by simpa only [hP] using hJ.integral_prod_left, ?_⟩
  calc
    (∫ z, P z) = ∫ q, J q ∂(volume : Measure (ℝ × Space3)).prod volume := by
      rw [integral_prod _ hJ]
      simp only [hP]
    _ = ∫ p, Q p := by
      rw [integral_prod_symm _ hJ]
      simp only [hQ]

end QG.Scalar.Fields
