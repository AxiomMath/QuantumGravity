import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Positive dilation on the real Hilbert space of transverse amplitudes. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private dilate_add_amp dilate_smul_amp dilate_congr_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- The unitary one-particle dilation, regarded as a real linear isometry. -/
def orbitDilate {B : ℝ} (hB : 0 < B) : E →ₗᵢ[ℝ] E where
  toFun x := orbitPoint (dilate_valid hB (screen_valid x))
  map_add' x y := by
    have hx := dilate_valid hB (screen_valid x)
    have hy := dilate_valid hB (screen_valid y)
    apply Subtype.ext
    change ampLp (dilate B (frameRep (x + y))) =
      ampLp (dilate B (frameRep x)) + ampLp (dilate B (frameRep y))
    rw [← ampLp_add hx hy, ← dilate_add_amp]
    exact ampLp_congr (dilate_valid hB (screen_valid (x + y)))
      (dilate_valid hB (amplitude_add (screen_valid x) (screen_valid y)))
      (dilate_congr_amp hB (frameRep_add x y))
  map_smul' r x := by
    have hx := dilate_valid hB (screen_valid x)
    apply Subtype.ext
    change ampLp (dilate B (frameRep (r • x))) =
      (r : ℂ) • ampLp (dilate B (frameRep x))
    rw [← ampLp_smul (r : ℂ) hx, ← dilate_smul_amp]
    exact ampLp_congr (dilate_valid hB (screen_valid (r • x)))
      (dilate_valid hB (amplitude_smul (r : ℂ) (screen_valid x)))
      (dilate_congr_amp hB (frameRep_smul (r : ℂ) x))
  norm_map' x := by
    change ‖orbitPoint (dilate_valid hB (screen_valid x))‖ = ‖x‖
    rw [orbit_point_norm, ← orbit_screen_norm x]
    simp only [normAmp, dilate_pair hB]

theorem orbit_dilate_rep {B : ℝ} (hB : 0 < B) (x : E) :
    frameRep (orbitDilate hB x) =ᵐ[volume] dilate B (frameRep x) :=
  orbit_point_rep (dilate_valid hB (screen_valid x))

theorem orbit_dilate_point {B : ℝ} (hB : 0 < B) {f : Amp} (hf : Amplitude f) :
    orbitDilate hB (orbitPoint hf) = orbitPoint (dilate_valid hB hf) :=
  Subtype.ext (ampLp_congr (dilate_valid hB (screen_valid (orbitPoint hf))) (dilate_valid hB hf)
    (dilate_congr_amp hB (orbit_point_rep hf)))

theorem orbit_dilate_point_rep {B : ℝ} (hB : 0 < B) {f : Amp} (hf : Amplitude f) :
    frameRep (orbitDilate hB (orbitPoint hf)) =ᵐ[volume] dilate B f := by
  rw [orbit_dilate_point hB hf]
  exact orbit_point_rep (dilate_valid hB hf)

theorem orbit_dilate_inverse {B : ℝ} (hB : 0 < B) (x : E) :
    orbitDilate hB (orbitDilate (inv_pos.mpr hB) x) = x := by
  apply Subtype.ext
  apply frameRep_ext
  refine (orbit_dilate_rep hB _).trans
    ((dilate_congr_amp hB (orbit_dilate_rep (inv_pos.mpr hB) x)).trans ?_)
  rw [dilate_inverse hB]

theorem orbit_dilate_inverse_left {B : ℝ} (hB : 0 < B) (x : E) :
    orbitDilate (inv_pos.mpr hB) (orbitDilate hB x) = x := by
  simpa only [inv_inv] using orbit_dilate_inverse (inv_pos.mpr hB) x

end QG.Scalar.Dynamics.Einstein
