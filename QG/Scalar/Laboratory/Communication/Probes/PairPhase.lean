import QG.Scalar.Laboratory.Communication.Probes.PairFlight
import QG.Scalar.Fields.SplitStress.LabSplitSingleFubini

/-! The two signs on an open Wick pair have independent coherent inputs and one phase. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private flightPhase from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private singleFlight_phase from QG.Scalar.Fields.SplitStress.LabSplitSingleFubini
open private tensor_mem from QG.Boson.PlaneSquare

def pairFrequency (e b : Bool) (q : MomentumPair) : ℝ :=
  labSplitLegSign e * ‖q.1‖ + labSplitLegSign b * ‖q.2‖

def pairMomentum (e b : Bool) (q : MomentumPair) : Space3 :=
  -(reflectLeg e q.1) - reflectLeg b q.2

def pairAmplitude (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s : Spins 3) (e b : Bool) (n : ℕ) (f g : Amp) (q : MomentumPair) : ℂ :=
  labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b q *
    incident e f g q.1 (s 1) * incident b f g q.2 (s 2)

theorem mode_mem {c : Constants} {cut : ShearCut}
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (R : Smoothing) (s : Spins 3) (e b : Bool) (n : ℕ) :
    MemLp (labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b) 2 volume := by
  obtain ⟨_, _, hDom⟩ := labSplitWickMode_weighted_tendsto (c := c) hC hlog hzero hK
  have hClose : ∀ a b, |(1 : Mat3) a b - (1 : Mat3) a b| ≤ 3 / 16 := by
    intro a b
    norm_num
  have hWeight (q : MomentumPair) : |(1 : ℝ)| ≤ removalWeight q.1 * removalWeight q.2 := by
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hn, _, _⟩ :=
    hDom R 1 Matrix.PosDef.one hClose 0 s e b (w := fun _ => 1) measurable_const hWeight
  simpa only [Complex.ofReal_one, one_mul] using hn n

theorem pairAmplitude_integrable {c : Constants} {K : Shell 3 → Spins 3 → ℂ}
    {R : Smoothing} {s : Spins 3} {e b : Bool} {n : ℕ}
    (hL : MemLp (labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b) 2 volume)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (pairAmplitude c K R s e b n f g) := by
  have hTensor : MemLp (fun q : MomentumPair =>
      incident e f g q.1 (s 1) * incident b f g q.2 (s 2)) 2 volume :=
    tensor_mem (incident_mem e hf hg (s 1)) (incident_mem b hf hg (s 2))
  refine (hL.integrable_mul hTensor).congr (ae_of_all _ fun q => ?_)
  exact (mul_assoc _ _ _).symm

theorem incident_phase (e : Bool) (f g : Amp) (u : ℝ) (k : Space3) (i : Component) :
    incident e (freeFlight u f) (freeFlight u g) k i =
      flightPhase (labSplitLegSign e * ‖k‖) u * incident e f g k i := by
  exact singleFlight_phase e f g u k i

theorem pairFlight_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s : Spins 3) (e b : Bool) (n : ℕ) (p : ℝ × Space3) (f g : Amp) :
    pairFlight c K R s e b n p f g =
      ∫ q, flightPhase (pairFrequency e b q) p.1 *
        labSplitTranslationPhase (pairMomentum e b q) p.2 * pairAmplitude c K R s e b n f g q := by
  have hProfile : transform (labSplitBump R n p.2) =
      fun k => labSplitTranslationPhase k p.2 * labSplitProbeProfile R n k :=
    funext (labSplitBump_transform R n p.2)
  have hPhase (x y t : ℝ) : flightPhase (x + y) t = flightPhase x t * flightPhase y t := by
    simp only [flightPhase, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [pairFlight]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [hProfile, labSplitWickMode_phase c K 1 0 s (labSplitProbeProfile R n) e b q p.2,
    incident_phase e f g p.1 q.1 (s 1), incident_phase b f g p.1 q.2 (s 2)]
  simp only [pairFrequency, hPhase, pairMomentum, pairAmplitude]
  ring

end QG.Scalar.Measurements.Laboratory
