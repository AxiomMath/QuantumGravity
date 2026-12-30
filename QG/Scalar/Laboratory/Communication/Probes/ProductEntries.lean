import QG.Scalar.Laboratory.Communication.Probes.LinearPhase
import QG.Scalar.Laboratory.Communication.Probes.PairPhase
import QG.Scalar.Laboratory.Communication.Probes.ProductAverage

/-! The three and four incident variables in a physical normal product. -/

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

theorem pairFrequency_measurable (e b : Bool) : Measurable (pairFrequency e b) := by
  exact (measurable_const.mul measurable_fst.norm).add
    (measurable_const.mul measurable_snd.norm)

theorem pairMomentum_measurable (e b : Bool) : Measurable (pairMomentum e b) := by
  exact (((reflectLeg e).measurable.comp measurable_fst).neg).sub
    ((reflectLeg b).measurable.comp measurable_snd)

def cubicAverage (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) (j : Index) (a : Bool) (s : Spins 3) (e b : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (q : Space3 × MomentumPair) : ℂ :=
  labSplitTimeFactor R ρ (labSplitLegSign a * ‖q.1‖ + pairFrequency e b q.2) *
    labSplitCenterFactor R ρ r (-(reflectLeg a q.1) + pairMomentum e b q.2) *
    (labSplitLegConj a (labSplitY c 1 j q.1 sc * labSplitProbeProfile R n q.1) *
      labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b q.2)

def quarticAverage (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool)
    (ρ : ℝ) (r : Space3) (n : ℕ) (q : MomentumPair × MomentumPair) : ℂ :=
  labSplitTimeFactor R ρ (pairFrequency e b q.1 + pairFrequency d a q.2) *
    labSplitCenterFactor R ρ r (pairMomentum e b q.1 + pairMomentum d a q.2) *
    (labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b q.1 *
      labSplitWickMode c K 1 0 t (labSplitProbeProfile R n) d a q.2)

theorem cubic_entry {c : Constants} {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (j : Index) (a : Bool) (s : Spins 3) (e b : Bool) (n : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P := symbolEntry R ρ r (linearFlight c R j a * pairFlight c K R s e b) n f g
    Integrable P ∧ (∫ p, P p) =
      ∫ q : Space3 × MomentumPair, cubicAverage c K R j a s e b ρ r n q *
        incident a f g q.1 sc * incident e f g q.2.1 (s 1) * incident b f g q.2.2 (s 2) := by
  intro P
  let ω (k : Space3) := labSplitLegSign a * ‖k‖
  let m (k : Space3) := -(reflectLeg a k)
  have hω : Measurable ω := measurable_const.mul measurable_id.norm
  have hm : Measurable m := (reflectLeg a).measurable.neg
  have hPair := mode_mem (c := c) hC hK hlog hzero R s e b n
  obtain ⟨hI, hEntry⟩ := product_average hω hm (linearAmplitude_integrable c R j a n hf hg)
    (pairFrequency_measurable e b) (pairMomentum_measurable e b)
    (pairAmplitude_integrable hPair hf hg) R hρ r
  have hP : P = fun p => ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ((∫ k, flightPhase (ω k) p.1 * labSplitTranslationPhase (m k) p.2 *
          linearAmplitude c R j a n f g k) *
        (∫ q, flightPhase (pairFrequency e b q) p.1 *
          labSplitTranslationPhase (pairMomentum e b q) p.2 * pairAmplitude c K R s e b n f g q)) := by
    funext p
    simp only [P, symbolEntry, Pi.mul_apply, linearFlight_phase, pairFlight_phase, ω, m]
  rw [hP]
  refine ⟨hI, hEntry.trans (integral_congr_ae (ae_of_all _ fun q => ?_))⟩
  dsimp only [cubicAverage, linearAmplitude, pairAmplitude, ω, m]
  ring

theorem quartic_entry {c : Constants} {cut : ShearCut} {K : Shell 3 → Spins 3 → ℂ} {C : ℝ}
    (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool) (n : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let P := symbolEntry R ρ r (pairFlight c K R s e b * pairFlight c K R t d a) n f g
    Integrable P ∧ (∫ p, P p) =
      ∫ q : MomentumPair × MomentumPair, quarticAverage c K R s e b t d a ρ r n q *
        incident e f g q.1.1 (s 1) * incident b f g q.1.2 (s 2) *
        incident d f g q.2.1 (t 1) * incident a f g q.2.2 (t 2) := by
  intro P
  have hFirst := mode_mem (c := c) hC hK hlog hzero R s e b n
  have hSecond := mode_mem (c := c) hC hK hlog hzero R t d a n
  obtain ⟨hI, hEntry⟩ := product_average
    (pairFrequency_measurable e b) (pairMomentum_measurable e b) (pairAmplitude_integrable hFirst hf hg)
    (pairFrequency_measurable d a) (pairMomentum_measurable d a) (pairAmplitude_integrable hSecond hf hg)
    R hρ r
  have hP : P = fun p => ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
      ((∫ q, flightPhase (pairFrequency e b q) p.1 *
          labSplitTranslationPhase (pairMomentum e b q) p.2 * pairAmplitude c K R s e b n f g q) *
        (∫ q, flightPhase (pairFrequency d a q) p.1 *
          labSplitTranslationPhase (pairMomentum d a q) p.2 * pairAmplitude c K R t d a n f g q)) := by
    funext p
    simp only [P, symbolEntry, Pi.mul_apply, pairFlight_phase]
  rw [hP]
  refine ⟨hI, hEntry.trans (integral_congr_ae (ae_of_all _ fun q => ?_))⟩
  dsimp only [quarticAverage, pairAmplitude]
  ring

end QG.Scalar.Measurements.Laboratory
