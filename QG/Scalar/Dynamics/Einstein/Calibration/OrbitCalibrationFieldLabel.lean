import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFieldLipschitz
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationHamiltonLine

/-! The velocity selected by the real Riesz representation gives
exactly the normalized variation and all label domains in the
physical motion equation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

def label (S : OrbitBank) (c : Constants) (x : E) : Amp :=
  orbitHamiltonLabel c (fderiv ℝ (S.energy c) x)

theorem field_label (S : OrbitBank) (c : Constants) (x : E) :
    toAmp c (S.field c x) = (-1 / c.hbar : ℝ) • S.label c x :=
  orbit_hamilton_label_velocity c _

theorem label_valid (S : OrbitBank) (c : Constants) {x : Amp}
    (hx : Amplitude x) (hx₂ : X 2 x) : Amplitude (S.label c (orbitPoint hx)) :=
  orbit_hamilton_label_valid c _ (((field_size c).choose_spec.2 S hx hx₂).1)

theorem label_weighted (S : OrbitBank) (c : Constants) {x : Amp} (hx : Amplitude x)
    (hx₂ : X 2 x) (hi : Amplitude (weightAmp orbitInfraWeight x)) {k : ℕ} (hxk : X k x) :
    Amplitude (weightAmp (labelWeight k) (S.label c (orbitPoint hx))) := by
  have hY := ((field_order c k).choose_spec.2 S hx hx₂ hxk).1
  have hI := ((field_infrared c).choose_spec.2 S hx hx₂ hi).1
  have h := (orbit_label_moments_of_energy c k hY hI).2.1
  rw [S.field_label,weightAmp_real_smul] at h
  have hl := Fields.line_valid h ((-1 / c.hbar : ℝ)⁻¹)
  rwa [inv_smul_smul₀ (div_ne_zero (by norm_num) c.quantum.ne')] at hl

theorem label_variation (S : OrbitBank) (c : Constants) {x : Amp} (hx : Amplitude x)
    (hx₂ : X 2 x) (hi : Amplitude (weightAmp orbitInfraWeight x))
    {h : Amp} (hh : Amplitude h) (hw : ∀ k, Amplitude (weightAmp (labelWeight k) h)) :
    HasDerivAt (fun r : ℝ => orbitCalibrationHamiltonian S.windows S.first S.colour
        (einsteinTable c S.widths S.width_pos) S.L (toAmp c x + r • h))
      (-2 * (pairAmp (S.label c (orbitPoint hx)) h).im) 0 :=
  S.variation c hx (orbit_label_moments_of_energy c 2 hx₂ hi).1 h hh hw

end OrbitBank

end QG.Scalar.Dynamics.Einstein
