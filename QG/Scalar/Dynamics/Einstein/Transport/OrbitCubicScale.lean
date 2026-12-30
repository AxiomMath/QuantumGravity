import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleBilinear
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityLaws

/-! The real scaling laws for the one-shell cubic scalar and velocity. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private middle_dilate_real_smul from QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleBilinear
open private idealColourPower_smul from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial

set_option autoImplicit false

private theorem orbit_cubic_center_smul (L R : ℝ) (f : Amp) :
    dilate L (L • (R • f)) = R • dilate L (L • f) := by
  rw [smul_comm L R, middle_dilate_real_smul]

/-- Scaling the amplitude scales the cubic shell scalar by the cube. -/
theorem orbit_cubic_scalar {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp}
    (hf : Amplitude f) (R : ℝ) :
    newtonCubicScalar C w i L (R • f) = R^3 * newtonCubicScalar C w i L f := by
  let X := dilate L (L • f)
  let A := newtonCubicBlock C w i
  have hX : Amplitude X := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
  have hSymbol : idealColourSymbol completedSectors A ((R : ℂ) • X) ((R : ℂ) • X) =
      (R : ℂ)^3 * idealColourSymbol completedSectors A X X := by
    simp only [idealColourSymbol, idealColourPower_smul completedSectors _ _ hX,
      pow_one, map_smul, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal]
    ring
  change (idealColourSymbol completedSectors A (dilate L (L • (R • f)))
    (dilate L (L • (R • f)))).re = R^3 * (idealColourSymbol completedSectors A X X).re
  rw [orbit_cubic_center_smul]
  change (idealColourSymbol completedSectors A ((R : ℂ) • X) ((R : ℂ) • X)).re = _
  rw [hSymbol, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Scaling the amplitude scales the cubic shell velocity quadratically almost everywhere. -/
theorem orbit_cubic_velocity {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp}
    (hf : Amplitude f) (R : ℝ) :
    newtonCubicVelocity C w i hL (line_valid hf R) =ᵐ[volume]
      R^2 • newtonCubicVelocity C w i hL hf := by
  have hL₀ := zero_lt_one.trans_le hL
  let X := dilate L (L • f)
  let A := newtonCubicBlock C w i
  have hX : Amplitude X := dilate_valid hL₀ (line_valid hf L)
  have hLab {g : Amp} (hg : Amplitude g) (he : g = R • X) :
      idealColourVelocity completedSectors c A hg =ᵐ[volume]
        R^2 • idealColourVelocity completedSectors c A hX := by
    subst g
    exact idealColourVelocity_real_smul completedSectors c A hX R
  have hScale := hLab (dilate_valid hL₀ (line_valid (line_valid hf R) L))
    (orbit_cubic_center_smul L R f)
  exact (dilate_congr_amp (inv_pos.mpr hL₀) hScale).trans (Filter.EventuallyEq.of_eq
    (middle_dilate_real_smul L⁻¹ (R^2) (idealColourVelocity completedSectors c A hX)))

end QG.Scalar.Dynamics.Einstein
