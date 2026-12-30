import QG.Scalar.Laboratory.Communication.Probes.DoublePhase
import QG.Scalar.Laboratory.Communication.Probes.ProductEntries

/-! The two external legs after the physical screen contraction. The time and
centre factors see their signed totals, with the internal line integrated first. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Canonical.AppliedStress (timeBump centerBump)
open private flightPhase from QG.Scalar.Fields.SplitStress.LabSplitFubini

def doubleAverage (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) (s t : Spins 3) (e d : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (q : MomentumPair) : ℂ :=
  labSplitTimeFactor R ρ (pairFrequency e d q) *
    labSplitCenterFactor R ρ r (pairMomentum e d q) * doubleKernel c K R s t e d n q

theorem double_entry {c : Constants} {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (s t : Spins 3) (e d : Bool) (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P := symbolEntry R ρ r (doubleFlight c K R s t e d) n f g
    Integrable P ∧ (∫ p, P p) =
      ∫ q : MomentumPair, doubleAverage c K R s t e d ρ r n q *
        incident e f g q.1 (s 1) * incident d f g q.2 (t 1) := by
  intro P
  have hZ : Integrable (doubleAmplitude c K R s t e d n f g) :=
    contract_integrable (mode_mem (c := c) hC hK hlog hzero R s e false n)
      (mode_mem (c := c) hC hK hlog hzero R t d true n)
      (incident_mem e hf hg (s 1)) (incident_mem d hf hg (t 1)) (s 2) (t 2)
  obtain ⟨hInt, hEntry⟩ := phase_average (pairFrequency_measurable e d)
    (pairMomentum_measurable e d) hZ R hρ r
  have hP : P = fun p => ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ∫ q, flightPhase (pairFrequency e d q) p.1 *
        labSplitTranslationPhase (pairMomentum e d q) p.2 *
          doubleAmplitude c K R s t e d n f g q := by
    funext p
    exact congrArg (_ * ·) (doubleFlight_phase c K R s t e d n p f g)
  rw [hP]
  refine ⟨hInt, hEntry.trans (integral_congr_ae (ae_of_all _ fun q => ?_))⟩
  simp only [doubleAverage, doubleAmplitude, mul_assoc]

end QG.Scalar.Measurements.Laboratory
