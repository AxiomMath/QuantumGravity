import QG.Scalar.Laboratory.Communication.Probes.Expansion
import QG.Scalar.Fields.SplitStress.LabSplitSinglePhase

/-! The ordinary axis in a normal product with one Wick pair. -/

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
open private flightPair_integral flightLeg from QG.Scalar.Fields.SplitStress.LabSplitFubini
open private legConj_phase from QG.Scalar.Fields.SplitStress.LabSplitSinglePhase

def linearAmplitude (c : Constants) (R : Smoothing) (j : Index) (e : Bool)
    (n : ℕ) (f g : Amp) (k : Space3) : ℂ :=
  labSplitLegConj e (labSplitY c 1 j k sc * labSplitProbeProfile R n k) *
    incident e f g k sc

theorem linearAmplitude_integrable (c : Constants) (R : Smoothing) (j : Index) (e : Bool)
    (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (linearAmplitude c R j e n f g) := by
  have hAxis := (Boson.amplitude_valid c.quantum (labSplitAxes c 1 (labSplitBump R n 0) j)).1 sc
  have hProfile : MemLp (fun k => labSplitY c 1 j k sc * labSplitProbeProfile R n k) 2 volume := by
    simpa only [labSplitBumpAxes_amplitude, labSplitTranslationPhase, inner_zero_right,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, labSplitProbeProfile] using hAxis
  have hConj : MemLp
      (fun k => labSplitLegConj e (labSplitY c 1 j k sc * labSplitProbeProfile R n k)) 2 volume := by
    cases e
    · exact hProfile.star
    · exact hProfile
  exact hConj.integrable_mul (incident_mem e hf hg sc)

theorem linearFlight_phase (c : Constants) (R : Smoothing)
    (j : Index) (e : Bool) (n : ℕ) (p : ℝ × Space3) (f g : Amp) :
    linearFlight c R j e n p f g =
      ∫ k, flightPhase (labSplitLegSign e * ‖k‖) p.1 *
        labSplitTranslationPhase (-(reflectLeg e k)) p.2 * linearAmplitude c R j e n f g k := by
  rw [linearFlight, flightPair_integral]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hAxis : labSplitScalarAmplitude c R 1 n j p.2 k =
      labSplitTranslationPhase k p.2 * (labSplitY c 1 j k sc * labSplitProbeProfile R n k) := by
    simp only [labSplitScalarAmplitude, labSplitBumpAxes_amplitude, labSplitProbeProfile]
    ring
  have hReflect : reflectLeg (!e) k = -(reflectLeg e k) := by
    cases e <;> simp [reflectLeg]
  have hIncident : labSplitLegConj (!e) ((if e then f else g) k sc) = incident e f g k sc := by
    cases e <;> rfl
  have hPhase := legConj_phase (!e) k p.2 (labSplitY c 1 j k sc * labSplitProbeProfile R n k)
  rw [Bool.not_not, hReflect] at hPhase
  simp only [flightLeg, hAxis, hIncident, hPhase, linearAmplitude]
  ring

end QG.Scalar.Measurements.Laboratory
