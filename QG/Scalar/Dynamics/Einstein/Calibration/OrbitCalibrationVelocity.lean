import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDualTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTest

/-! Energy-coordinate Hamiltonian velocity. The physical frequency
comes from the two square roots in the amplitude-coordinate pairing. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitVelocity (F : E →L[ℝ] ℝ) : Amp :=
  (-Complex.I/2:ℂ) • weightAmp (fun k => ‖k‖) (orbitRiesz F)

theorem orbit_velocity_sub (F G : E →L[ℝ] ℝ) :
    orbitVelocity (F - G) =ᵐ[volume] orbitVelocity F - orbitVelocity G := by
  rw [orbitVelocity,orbitVelocity,orbitVelocity,← smul_sub,← weightAmp_sub]
  filter_upwards [orbit_riesz_sub F G] with k hk
  simp only [Pi.smul_apply,weightAmp,hk]

theorem orbit_riesz_velocity (F : E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, Amplitude z → ∀ hz : Amplitude (weightAmp (fun k => ‖k‖) z),
      |F (orbitPoint hz)| ≤ C * normAmp z) :
    Amplitude (orbitVelocity F) ∧ normAmp (orbitVelocity F) ≤ C := by
  obtain ⟨hu,hn⟩ := orbit_riesz_weighted_bound F measurable_norm hC h
  refine ⟨amplitude_smul _ hu,?_⟩
  rw [orbitVelocity,← ampLp_norm (amplitude_smul _ hu),ampLp_smul _ hu,norm_smul,
    ampLp_norm hu,norm_div,norm_neg,Complex.norm_I,Complex.norm_two]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans hn

theorem orbit_weighted_velocity (F : E →L[ℝ] ℝ) {W : Space3 → ℝ} (hm : Measurable W)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, Amplitude z → ∀ hz : Amplitude (weightAmp (orbitTestWeight W) z),
      |F (orbitPoint hz)| ≤ C * normAmp z) :
    Amplitude (weightAmp W (orbitVelocity F)) ∧ normAmp (weightAmp W (orbitVelocity F)) ≤ C := by
  have hw : Measurable (orbitTestWeight W) := measurable_norm.mul hm
  obtain ⟨hu,hn⟩ := orbit_riesz_weighted_bound F hw hC h
  have he : weightAmp W (orbitVelocity F) =
      (-Complex.I/2:ℂ) • weightAmp (orbitTestWeight W) (orbitRiesz F) := by
    funext k
    simp only [weightAmp,orbitVelocity,Pi.smul_apply,orbitTestWeight,Complex.ofReal_mul,mul_smul]
    rw [smul_comm (W k : ℂ) (-Complex.I/2:ℂ),smul_comm (W k : ℂ) (‖k‖:ℂ)]
  rw [he]
  refine ⟨amplitude_smul _ hu,?_⟩
  rw [← ampLp_norm (amplitude_smul _ hu),ampLp_smul _ hu,norm_smul,
    ampLp_norm hu,norm_div,norm_neg,Complex.norm_I,Complex.norm_two]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans hn

theorem orbit_velocity_gap (F G : E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, Amplitude z → ∀ hz : Amplitude (weightAmp (fun k => ‖k‖) z),
      |(F - G) (orbitPoint hz)| ≤ C * normAmp z) :
    normAmp (orbitVelocity F - orbitVelocity G) ≤ C :=
  (normAmp_ae_eq (orbit_velocity_sub F G)).symm.trans_le (orbit_riesz_velocity _ hC h).2

end QG.Scalar.Dynamics.Einstein
