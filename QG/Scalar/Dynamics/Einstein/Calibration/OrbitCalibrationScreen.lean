import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneSum
import QG.Scalar.Fields.Operators.LabelDual

/-! Unit-shell energy coordinates and taper norms on the real
Hilbert space of transverse amplitudes. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private orbit_calibration_taper_measurable orbit_calibration_taper_bounds
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms
open private weighted_amp_of_bound normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitPoint {f : Amp} (hf : Amplitude f) : E :=
  ⟨ampLp f, by
    change ∀ᵐ k ∂volume, Screen k (frameRep (ampLp f) k)
    filter_upwards [frameRep_ampLp hf,hf.2] with k hk hs
    rwa [hk]⟩

theorem orbit_point_rep {f : Amp} (hf : Amplitude f) : frameRep (orbitPoint hf) =ᵐ[volume] f :=
  frameRep_ampLp hf

theorem orbit_point_norm {f : Amp} (hf : Amplitude f) : ‖orbitPoint hf‖ = normAmp f :=
  ampLp_norm hf

theorem orbit_screen_norm (x : E) : normAmp (frameRep x) = ‖x‖ := by
  rw [← ampLp_norm (screen_valid x), screen_rep]
  rfl

theorem orbit_point_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    orbitPoint (amplitude_add hf hg) = orbitPoint hf + orbitPoint hg :=
  Subtype.ext (ampLp_add hf hg)

theorem orbit_point_smul (a : ℝ) {f : Amp} (hf : Amplitude f) (h : Amplitude (a • f)) :
    orbitPoint h = a • orbitPoint hf := by
  refine Subtype.ext ?_
  exact ampLp_smul (a : ℂ) hf

def orbitTaperNorm (j : ℕ) (a : Fin 2) (x : E) : ℝ :=
  normAmp (weightAmp (orbitCalibrationTaper j a) (frameRep x))

theorem orbit_taper_norm_nonneg (j : ℕ) (a : Fin 2) (x : E) : 0 ≤ orbitTaperNorm j a x :=
  Real.sqrt_nonneg _

theorem orbit_taper_valid (j : ℕ) (a : Fin 2) {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp (orbitCalibrationTaper j a) f) :=
  weighted_amp_of_bound hf (orbit_calibration_taper_measurable j a) zero_le_one fun k =>
    (abs_of_nonneg (orbit_calibration_taper_bounds j a k).1).trans_le
      (orbit_calibration_taper_bounds j a k).2

theorem orbit_taper_norm_le (j : ℕ) (a : Fin 2) (x : E) : orbitTaperNorm j a x ≤ ‖x‖ := by
  have h := normAmp_weighted_le (screen_valid x) (orbit_calibration_taper_measurable j a)
    zero_le_one (fun k => (abs_of_nonneg (orbit_calibration_taper_bounds j a k).1).trans_le
      (orbit_calibration_taper_bounds j a k).2)
  rwa [one_mul,orbit_screen_norm] at h

theorem orbit_taper_norm_mono (j : ℕ) (x : E) : orbitTaperNorm j 0 x ≤ orbitTaperNorm j 1 x := by
  let z := weightAmp (orbitCalibrationTaper j 1) (frameRep x)
  have hz : Amplitude z := orbit_taper_valid j 1 (screen_valid x)
  have he : weightAmp (orbitCalibrationTaper j 0) (frameRep x) = (unitBand j).indicator z := by
    funext k
    by_cases hk : k ∈ unitBand j
    · rw [indicator_of_mem hk]
      change (((unitBand j).indicator (fun q => min 1 (Real.sqrt ‖q‖)⁻¹) k : ℝ):ℂ) • frameRep x k = _
      rw [indicator_of_mem hk]
      rfl
    · simp [orbitCalibrationTaper, weightAmp, hk]
  apply (sq_le_sq₀ (orbit_taper_norm_nonneg _ _ _) (orbit_taper_norm_nonneg _ _ _)).mp
  rw [orbitTaperNorm, he, ← orbit_calibration_annulus_mass hz]
  exact orbit_calibration_annulus_mass_le hz

end QG.Scalar.Dynamics.Einstein
