import QG.Scalar.Laboratory.Communication.Probes.DoubleFlight
import QG.Scalar.Laboratory.Communication.Probes.PairPhase

/-! The two signs on the shared mode remove the internal momentum from the phase. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Boson.TensorTests
open private flightPhase from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private translationPhase_add from QG.Scalar.Fields.SplitStress.LabSplitPhases

def doubleKernel (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s t : Spins 3) (e d : Bool) (n : ℕ) (q : MomentumPair) : ℂ :=
  let mode := fun u => labSplitWickMode c K 1 0 u (labSplitProbeProfile R n)
  ∫ k, mode s e false (q.1,k) * mode t d true (q.2,k) * screenCoordinate (t 2) k (s 2)

def doubleAmplitude (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s t : Spins 3) (e d : Bool) (n : ℕ) (f g : Amp) (q : MomentumPair) : ℂ :=
  doubleKernel c K R s t e d n q * incident e f g q.1 (s 1) * incident d f g q.2 (t 1)

theorem doubleFlight_phase (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)
    (s t : Spins 3) (e d : Bool) (n : ℕ) (p : ℝ × Space3) (f g : Amp) :
    doubleFlight c K R s t e d n p f g =
      ∫ q, flightPhase (pairFrequency e d q) p.1 *
        labSplitTranslationPhase (pairMomentum e d q) p.2 *
          doubleAmplitude c K R s t e d n f g q := by
  let mode (u : Spins 3) := labSplitWickMode c K 1 0 u (transform (labSplitBump R n p.2))
  have hProfile : transform (labSplitBump R n p.2) =
      fun k => labSplitTranslationPhase k p.2 * labSplitProbeProfile R n k :=
    funext (labSplitBump_transform R n p.2)
  have hKernel (q : MomentumPair) :
      (∫ k, mode s e false (q.1,k) * mode t d true (q.2,k) * screenCoordinate (t 2) k (s 2)) =
        labSplitTranslationPhase (pairMomentum e d q) p.2 * doubleKernel c K R s t e d n q := by
    rw [doubleKernel, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only [mode]
    rw [hProfile, labSplitWickMode_phase c K 1 0 s (labSplitProbeProfile R n) e false (q.1,k) p.2,
      labSplitWickMode_phase c K 1 0 t (labSplitProbeProfile R n) d true (q.2,k) p.2]
    have hSpatial :
        labSplitTranslationPhase (-(reflectLeg e q.1) - reflectLeg false k) p.2 *
          labSplitTranslationPhase (-(reflectLeg d q.2) - reflectLeg true k) p.2 =
            labSplitTranslationPhase (pairMomentum e d q) p.2 := by
      rw [← translationPhase_add]
      congr 1
      change (-(reflectLeg e q.1) - k) + (-(reflectLeg d q.2) - (-k)) =
        -(reflectLeg e q.1) - reflectLeg d q.2
      abel
    rw [← hSpatial]
    ring
  have hPhase (x y u : ℝ) : flightPhase (x + y) u = flightPhase x u * flightPhase y u := by
    simp only [flightPhase, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [doubleFlight]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change (∫ k, mode s e false (q.1,k) * mode t d true (q.2,k) * screenCoordinate (t 2) k (s 2)) *
    incident e (freeFlight p.1 f) (freeFlight p.1 g) q.1 (s 1) *
      incident d (freeFlight p.1 f) (freeFlight p.1 g) q.2 (t 1) = _
  rw [hKernel, incident_phase e f g p.1 q.1 (s 1), incident_phase d f g p.1 q.2 (t 1)]
  simp only [pairFrequency, hPhase, doubleAmplitude]
  ring

end QG.Scalar.Measurements.Laboratory
