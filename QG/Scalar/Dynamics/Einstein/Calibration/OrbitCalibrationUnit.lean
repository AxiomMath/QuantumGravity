import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNormalized

/-! The installed Einstein scalar is exactly the smooth function
on the real Hilbert space of unit energy variables. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitUnit (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) : E → ℝ :=
  orbitDiagonal (orbitNormalized c j hℓ)

theorem orbit_unit_smooth (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (orbitUnit c j hℓ) :=
  orbit_diagonal_smooth (orbit_normalized_smooth c j hℓ)

theorem orbit_unit_empty (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (x : E)
    (hx : orbitTaperNorm j 0 x = 0) :
    fderiv ℝ (orbitUnit c j hℓ) x = 0 ∧ fderiv ℝ (fderiv ℝ (orbitUnit c j hℓ)) x = 0 := by
  have he : orbitUnit c j hℓ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [orbit_clip_eventually_zero j x hx] with y hy
    change orbitClip j y * orbitBare c j hℓ y (fun _ => y) = 0
    rw [hy,zero_mul]
  rw [he.fderiv_eq (𝕜 := ℝ), (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  simp only [fderiv_fun_const,fderiv_zero,Pi.zero_apply,and_self]

theorem orbit_unit_installed (j d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) {l : ℝ} (hl : 0 < l)
    {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    orbitCalibrationScalar (einsteinTable c w hw) j d l f =
      orbitUnit c j (hw j)
        (orbitPoint (newton_shell_label_spec hl (by positivity : 0 < (2:ℝ)^d) hf hE).2.1) := by
  have hr : 0 < (2:ℝ)^d := by positivity
  have hz := (newton_shell_label_spec hl hr hf hE).2.1
  let z := orbitPoint hz
  have ht (a : Fin 2) : orbitCalibrationReading c j d l f a = orbitTaperForm j a z z := by
    rw [orbit_calibration_reading_norm c j d a hl hf hE,orbit_taper_form_diag]
    refine congrArg (· ^ 2) (normAmp_congr ?_)
    filter_upwards [orbit_point_rep hz] with k hk
    simp only [weightAmp,z,hk]
  change (orbitCalibrationSymbol j (orbitCalibrationReading c j d l f))^2 *
    orbitCalibrationValues (einsteinTable c w hw j) l (2^d) f =
      orbitClip j z * orbitAnchorForm c j (hw j) (fun _ => z) (fun _ => z)
  rw [orbitCalibrationSymbol,ht,ht,orbitClip,orbit_calibration_factors_eq,
    (orbit_calibration_anchor j w hw hl hr hf hE).2,orbit_anchor_form_apply,
    orbit_mixed_diagonal c j (hw j) hz]

end QG.Scalar.Dynamics.Einstein
