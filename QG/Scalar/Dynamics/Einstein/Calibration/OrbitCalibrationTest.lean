import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointPhysical

/-! Moving an unbounded physical test into the unit-shell frame.
One factor B is taken out before the annular estimates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private weightAmp_dilate from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

variable {B : ℝ}

def orbitTestWeight (W : Space3 → ℝ) (k : Space3) : ℝ := ‖k‖ * W k

def orbitTest (hB : 0 < B) (v : E) : E :=
  B⁻¹ • orbitDilate hB v

theorem orbit_test_scale (hB : 0 < B) (v : E) : orbitDilate hB v = B • orbitTest hB v :=
  (smul_inv_smul₀ hB.ne' _).symm

theorem orbit_test_rep (hB : 0 < B) {W : Space3 → ℝ} {z : Amp}
    (hv : Amplitude (weightAmp (orbitTestWeight W) z)) :
    frameRep (orbitTest hB (orbitPoint hv)) =ᵐ[volume]
      weightAmp (orbitTestWeight (fun p => W (B • p))) (dilate B z) := by
  have h := orbit_dilate_point_rep hB hv
  rw [← weightAmp_dilate] at h
  have he : frameRep (orbitTest hB (orbitPoint hv)) =ᵐ[volume]
      B⁻¹ • frameRep (orbitDilate hB (orbitPoint hv)) :=
    frameRep_smul (B⁻¹ : ℝ) (orbitDilate hB (orbitPoint hv))
  filter_upwards [he,h] with p hp hq
  rw [hp,Pi.smul_apply,hq]
  change (B⁻¹:ℝ) • ((‖B • p‖ * W (B • p)) • dilate B z p) =
    (‖p‖ * W (B • p)) • dilate B z p
  rw [norm_smul,Real.norm_of_nonneg hB.le,smul_smul, mul_assoc B,
    inv_mul_cancel_left₀ hB.ne']

theorem orbit_test_valid (hB : 0 < B) {W : Space3 → ℝ} {z : Amp}
    (hv : Amplitude (weightAmp (orbitTestWeight W) z)) :
    Amplitude (weightAmp (orbitTestWeight (fun p => W (B • p))) (dilate B z)) := by
  have h := orbit_test_rep hB hv
  have hs := screen_valid (orbitTest hB (orbitPoint hv))
  refine ⟨fun i => (memLp_congr_ae (h.mono fun _ hk => congrFun hk i)).mp (hs.1 i),?_⟩
  filter_upwards [h,hs.2] with k hk ht
  rwa [← hk]

end QG.Scalar.Dynamics.Einstein
