import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealShear
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficientPrimitive

/-! Exact finite-prefix polarization of the shear and contact primitives. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {H : Hilbert} {N : ℕ} {L : ℝ} {f g : Amp}

def pulseColourPrimitive (S : Sectors H) (R : Op H) (L : ℝ) (f : Amp) : ℝ :=
  (L^2)⁻¹ * (idealColourSymbol S R (pulseLab L f) (pulseLab L f)).re

def pulseTotalPrimitive (c : Constants) (A : Shear c) (S : Sectors H)
    (R : Op H) (L : ℝ) (f : Amp) : ℝ :=
  pulseShearPrimitive c A.cut L f + pulseColourPrimitive S R L f

def pulsePolar (D : Amp → ℝ) (f g : Amp) : ℝ :=
  (D (g+f) + D (g-f) - 2 * D g) / 2

private theorem pulseDual_lab_pair (hL : 0 < L) (z g : Amp) :
    pairAmp (L⁻¹ • dilate L⁻¹ z) g =
      (↑((L^2 : ℝ)⁻¹) : ℂ) * pairAmp z (pulseLab L g) := by
  have hd := dilate_pair hL (dilate L⁻¹ z) g
  rw [dilate_inverse hL] at hd
  change pairAmp ((↑(L⁻¹ : ℝ) : ℂ) • dilate L⁻¹ z) g =
    (↑((L^2 : ℝ)⁻¹) : ℂ) * pairAmp z ((L : ℂ) • dilate L g)
  rw [pair_smul_left, Complex.conj_ofReal, ← hd, pair_smul_right]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

private theorem pulseDual_lab_add (L : ℝ) (f g : Amp) :
    pulseLab L (f + g) = pulseLab L f + pulseLab L g := by
  simp only [pulseLab, dilate_add_amp, smul_add]

private theorem pulseDual_lab_sub (L : ℝ) (f g : Amp) :
    pulseLab L (f - g) = pulseLab L f - pulseLab L g := by
  funext k i
  simp only [pulseLab, dilate, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, mul_sub]

/-- The normalized colour velocity pairs with the even polarization of the
finite-cut contact symbol. -/
theorem pulseColourPrimitive_polarization (S : Sectors H) (c : Constants)
    {R : Op H} (hR : IsSelfAdjoint R) (hL : 0 < L) (hf : Amplitude f) (hg : Amplitude g) :
    let U := L⁻¹ • dilate L⁻¹ (idealColourVelocity S c R (pulseLab_valid hL hf))
    2 * c.hbar * (pairAmp U g).im = pulsePolar (pulseColourPrimitive S R L) f g := by
  dsimp only
  let x := pulseLab L f
  let y := pulseLab L g
  have hx : Amplitude x := pulseLab_valid hL hf
  have hy : Amplitude y := pulseLab_valid hL hg
  have hn : Amplitude ((-1 : ℝ) • x) := by
    simpa only [neg_one_smul] using amplitude_neg hx
  have hp := idealColourSymbol_translate S R hx hy hy
  have hm := idealColourSymbol_translate S R hn hy hy
  rw [idealColourSymbol_center_degree S R hx hy hy (-1)] at hm
  rw [neg_one_smul, ← sub_eq_add_neg] at hm
  have hEven : idealColourSymbol S R (y+x) (y+x) + idealColourSymbol S R (y-x) (y-x) -
      2 * idealColourSymbol S R y y = 2 * idealColourLinearSymbol S R x y y := by
    push_cast at hm
    linear_combination hp + hm
  have hStone : (idealColourLinearSymbol S R x y y).re =
      2 * c.hbar * (pairAmp (idealColourVelocity S c R hx) y).im := by
    rw [idealColourVelocity_symbol S c hR hx hy hy, idealColourStoneSymbol,
      ← pair_conj y (idealColourVelocity S c R hx),
      show (-1/c.hbar : ℝ)⁻¹ = -c.hbar by rw [inv_div]; ring]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hEvenRe := congrArg Complex.re hEven
  norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re] at hEvenRe
  rw [hStone] at hEvenRe
  rw [pulseDual_lab_pair hL, pulsePolar, pulseColourPrimitive, pulseColourPrimitive,
    pulseColourPrimitive, pulseDual_lab_add, pulseDual_lab_sub]
  simp only [Complex.im_ofReal_mul]
  change 2 * c.hbar * ((L^2)⁻¹ * (pairAmp (idealColourVelocity S c R hx) y).im) =
    ((L^2)⁻¹ * (idealColourSymbol S R (y+x) (y+x)).re +
      (L^2)⁻¹ * (idealColourSymbol S R (y-x) (y-x)).re -
      2 * ((L^2)⁻¹ * (idealColourSymbol S R y y).re)) / 2
  linear_combination -((L^2)⁻¹ / 2) * hEvenRe

private theorem pulseDual_primitive_valid (w : SplittingWindows N c) (S : Sectors H)
    (B : ℕ → Op H) (A : Shear c) (M : ℕ) (hL : 0 < L) (hf : Amplitude f) :
    Amplitude (idealPulsePrimitive w S B A L M f) := by
  rw [idealPulsePrimitive, dite_eq_left (pulseLab_valid hL hf)]
  exact amplitude_add (config_valid _) (idealColourVelocity_amplitude _ _ _ _)

/-- The normalized common laboratory primitive pairs exactly with the
polarization of the sum of its shear and prefix contact primitives. -/
theorem idealPulsePrimitive_polarization {P : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    (hB : PulseContacts P R ρ w S B) (A : Shear c) (M : ℕ)
    (hL : 0 < L) (hf : Amplitude f) (hg : Amplitude g) :
    2 * c.hbar * (pairAmp (L⁻¹ • dilate L⁻¹ (idealPulsePrimitive w S B A L M f)) g).im =
      pulsePolar (pulseTotalPrimitive c A S (pulseContactBlock S B (Finset.range M)) L) f g := by
  let C := pulseContactBlock S B (Finset.range M)
  let x := idealImpulseDrift A (pulseLab L f) 0
  let y := idealColourVelocity S c C (pulseLab_valid hL hf)
  have hx : Amplitude x := config_valid _
  have hy : Amplitude y := idealColourVelocity_amplitude _ _ _ _
  have hsplit : idealPulsePrimitive w S B A L M f = x + y := by
    rw [idealPulsePrimitive, dite_eq_left (pulseLab_valid hL hf)]
  rw [hsplit, dilate_add_amp, smul_add,
    pair_add_left (line_valid (dilate_valid (inv_pos.mpr hL) hx) _)
      (line_valid (dilate_valid (inv_pos.mpr hL) hy) _) hg, Complex.add_im, mul_add]
  have hs := pulseShearPrimitive_polarization A hL hf hg
  have hc := pulseColourPrimitive_polarization S c (pulseContactBlock_self hB (Finset.range M))
    hL hf hg
  change 2 * c.hbar * (pairAmp (L⁻¹ • dilate L⁻¹ x) g).im =
    pulsePolar (pulseShearPrimitive c A.cut L) f g at hs
  change 2 * c.hbar * (pairAmp (L⁻¹ • dilate L⁻¹ y) g).im =
    pulsePolar (pulseColourPrimitive S C L) f g at hc
  rw [hs, hc]
  simp only [pulsePolar, pulseTotalPrimitive, C]
  ring

end QG.Scalar.Dynamics.Radiation
