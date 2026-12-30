import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealShearDensity
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra

/-! The centered polarization of the comoving shear primitive. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private idealImpulseDrift_linear from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {L : ℝ} {f g : Amp}

/-- Pairing the normalized comoving drift with a valid amplitude gives the
even polarization of the installed cubic primitive. -/
theorem pulseShearPrimitive_polarization (A : Shear c) (hL : 0 < L)
    (hf : Amplitude f) (hg : Amplitude g) :
    let U := L⁻¹ • dilate L⁻¹ (idealImpulseDrift A (pulseLab L f) 0)
    2 * c.hbar * (pairAmp U g).im =
      (pulseShearPrimitive c A.cut L (g+f) + pulseShearPrimitive c A.cut L (g-f) -
        2 * pulseShearPrimitive c A.cut L g) / 2 := by
  dsimp only
  let d := shift (pulseLab L f)
  let u := shift (pulseLab L g)
  let v := ((A.form d).translated 0).drift (-1/c.hbar)
  have hplus : shift (pulseLab L (g+f)) = u+d := by
    have hLab : pulseLab L (g+f) = pulseLab L g + pulseLab L f := by
      funext k i
      simp only [pulseLab, dilate, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add]
    rw [hLab, shift_add (pulseLab_valid hL hg) (pulseLab_valid hL hf)]
  have hminus : shift (pulseLab L (g-f)) = u-d := by
    have hLab : pulseLab L (g-f) = pulseLab L g - pulseLab L f := by
      funext k i
      simp only [pulseLab, dilate, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, mul_sub]
    rw [hLab, shift_sub (pulseLab_valid hL hg) (pulseLab_valid hL hf)]
  have hDrift : idealImpulseDrift A (pulseLab L f) 0 = configuration v := by
    rw [idealImpulseDrift, shift_zero]
  have hPair : pairAmp (L⁻¹ • dilate L⁻¹ (idealImpulseDrift A (pulseLab L f) 0)) g =
      (↑((L^2 : ℝ)⁻¹) : ℂ) * pairAmp (configuration v) (pulseLab L g) := by
    have hd := dilate_pair hL (dilate L⁻¹ (configuration v)) g
    rw [dilate_inverse hL] at hd
    rw [hDrift]
    change pairAmp ((↑(L⁻¹ : ℝ) : ℂ) • dilate L⁻¹ (configuration v)) g = _
    rw [pair_smul_left, Complex.conj_ofReal, ← hd]
    change _ = (↑((L^2 : ℝ)⁻¹) : ℂ) * pairAmp (configuration v) ((L : ℂ) • dilate L g)
    rw [pair_smul_right]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  have hInner : ⟪v, u⟫_ℝ = (1/c.hbar) * (3 * A.A d d u) := by
    calc
      _ = -(-1/c.hbar) * ⟪riesz (((A.form d).translated 0).L :
          realFrameSpace →L[ℝ] ℝ), u⟫_ℝ := real_inner_smul_left _ _ _
      _ = -(-1/c.hbar) * ((A.form d).translated 0).L u :=
        congrArg (-(-1/c.hbar) * ·) (riesz_apply _ u)
      _ = _ := by
        rw [idealImpulseDrift_linear]
        simp [neg_div]
  have hIm := shift_inner v (pulseLab_valid hL hg)
  change ⟪v, u⟫_ℝ = 2 * (pairAmp (configuration v) (pulseLab L g)).im at hIm
  have hEven := (A.even u d).trans
    (congrArg (6 * ·) ((A.swap₁ u d d).trans (A.swap₂ d u d)))
  rw [pulseShearPrimitive_diagonal A hL (amplitude_add hg hf),
    pulseShearPrimitive_diagonal A hL (amplitude_sub hg hf),
    pulseShearPrimitive_diagonal A hL hg, hplus, hminus, hPair]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  change _ = ((L^2)⁻¹ * A.A (u+d) (u+d) (u+d) + (L^2)⁻¹ * A.A (u-d) (u-d) (u-d) -
    2 * ((L^2)⁻¹ * A.A u u u)) / 2
  have hQuantum : c.hbar ≠ 0 := c.quantum.ne'
  rw [hInner] at hIm
  field_simp [hQuantum] at hIm
  linear_combination -(L^2)⁻¹ * hIm - ((L^2)⁻¹ / 2) * hEven

end QG.Scalar.Dynamics.Radiation
