import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation

/-! `sp:I:qu:anchors`. The physical dyad and the two directional derivatives in the common
unweighted energy Hilbert space. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open private pathExport_label_energy from QG.Scalar.Laboratory.Paths.PathExportInverse
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

variable {B : ℝ}

def orbitDyad (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (hB : 0 < B) (x : E) : ℝ :=
  (B⁻¹)^2 * orbitUnit c j hℓ (Real.sqrt B • orbitDilate hB x)

theorem orbit_dyad_smooth (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (hB : 0 < B) :
    ContDiff ℝ ∞ (orbitDyad c j hℓ hB) :=
  contDiff_const.mul ((orbit_unit_smooth c j hℓ).comp
    (Real.sqrt B • (orbitDilate hB).toContinuousLinearMap).contDiff)

theorem orbit_dyad_installed (j d : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    {l : ℝ} (hl : 0 < l) {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    ((2:ℝ)^d/l)^2 * orbitCalibrationScalar (einsteinTable c w hw) j d l f =
      orbitDyad c j (hw j) (div_pos hl (by positivity : 0 < (2:ℝ)^d)) (orbitPoint hE) := by
  have hd : 0 < (2:ℝ)^d := by positivity
  let B := l/(2:ℝ)^d
  have hB : 0 < B := div_pos hl hd
  have hz := (newton_shell_label_spec hl hd hf hE).2.1
  have he : toEnergy c (newtonShellLabel f l (2^d)) =
      Real.sqrt B • dilate B (toEnergy c f) := by
    simpa only [newtonShellLabel,one_mul,B] using pathExport_label_energy c f hB 1
  have hp : orbitPoint hz = Real.sqrt B • orbitDilate hB (orbitPoint hE) := by
    rw [orbit_dilate_point hB hE, ← orbit_point_smul _ (dilate_valid hB hE)
      (Fields.line_valid (dilate_valid hB hE) _)]
    exact Subtype.ext (ampLp_congr hz (Fields.line_valid (dilate_valid hB hE) _) (.of_eq he))
  rw [orbit_unit_installed j d w hw hl hf hE,hp,orbitDyad,inv_div]

private theorem dyad_first {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (L : X →L[ℝ] X) (a : ℝ) (x v : X) :
    fderiv ℝ (fun y => a * f (L y)) x v = a * fderiv ℝ f (L x) (L v) := by
  have h := ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul a
  exact congrArg (fun D : X →L[ℝ] ℝ => D v) h.fderiv

theorem orbit_dyad_first (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (hB : 0 < B) (x v : E) :
    fderiv ℝ (orbitDyad c j hℓ hB) x v =
      (B⁻¹)^2 * fderiv ℝ (orbitUnit c j hℓ)
        (Real.sqrt B • orbitDilate hB x) (Real.sqrt B • orbitDilate hB v) :=
  dyad_first (orbit_unit_smooth c j hℓ) (Real.sqrt B • (orbitDilate hB).toContinuousLinearMap) _ x v

theorem orbit_dyad_second (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (hB : 0 < B) (x w v : E) :
    fderiv ℝ (fderiv ℝ (orbitDyad c j hℓ hB)) x w v =
      (B⁻¹)^2 * fderiv ℝ (fderiv ℝ (orbitUnit c j hℓ))
        (Real.sqrt B • orbitDilate hB x) (Real.sqrt B • orbitDilate hB w)
        (Real.sqrt B • orbitDilate hB v) := by
  let L := Real.sqrt B • (orbitDilate hB).toContinuousLinearMap
  have hs := orbit_unit_smooth c j hℓ
  have ht : ContDiff ℝ ∞ (fun y => fderiv ℝ (orbitUnit c j hℓ) y (L v)) :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (orbitDyad c j hℓ hB) y v) =
      fun y => (B⁻¹)^2 * fderiv ℝ (orbitUnit c j hℓ) (L y) (L v) :=
    funext fun y => orbit_dyad_first c j hℓ hB y v
  rw [← orbit_second_apply (orbit_dyad_smooth c j hℓ hB), he, dyad_first ht L,
    orbit_second_apply hs]
  rfl

end QG.Scalar.Dynamics.Einstein
