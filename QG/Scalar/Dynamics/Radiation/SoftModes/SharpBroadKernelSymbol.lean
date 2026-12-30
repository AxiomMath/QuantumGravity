import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundPolar

/-! Translation of the quadratic shell symbol and the symmetry of its polarization. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private idealColourPower_one_add idealColourPower_smul
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_comm
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
open private idealColourPolar_add_left
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourVelocityPolar_pair idealColourVelocityPolarBra
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBoundPolar

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem broad_kernel_conj {H : Hilbert} {R : Op H} (hR : IsSelfAdjoint R)
    (x y : H.E) : conj ⟪x, R y⟫_ℂ = ⟪y, R x⟫_ℂ := by
  rw [inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR y x

/-- Translating both entries of a quadratic shell symbol produces the
polarized Stone line and its scalar mean. -/
theorem broad_kernel_symbol {H : Hilbert} (S : Sectors H) (c : Constants)
    {R : Op H} (hR : IsSelfAdjoint R) {X U a b : Amp}
    (hX : Amplitude X) (hU : Amplitude U) (ha : Amplitude a) (hb : Amplitude b) :
    let g := (-2*c.hbar) • idealColourVelocityPolar S c R hX hU
    idealColourQuadraticSymbol S R X (a+U) (b+U) - idealColourQuadraticSymbol S R X a b =
      (-Complex.I)*(pairAmp a g - pairAmp g b) + (((pairAmp U g).im : ℝ) : ℂ) := by
  dsimp only
  let g : Amp := (-2*c.hbar) • idealColourVelocityPolar S c R hX hU
  let bra := idealColourVelocityPolarBra S R X U
  change _ = (-Complex.I)*(pairAmp a g - pairAmp g b) + (((pairAmp U g).im : ℝ) : ℂ)
  have hPair {d : Amp} (hd : Amplitude d) : pairAmp d g = Complex.I * bra d := by
    change pairAmp d (((-2*c.hbar : ℝ) : ℂ) • idealColourVelocityPolar S c R hX hU) = _
    rw [pair_smul_right, idealColourVelocityPolar_pair S c R hX hU hd, ← mul_assoc]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
  have hPower (d : Amp) : datedGapPower S 2 (d+U) =
      datedGapPower S 2 d + datedGapPower S 2 U + idealColourPolar S d U := by
    unfold idealColourPolar
    abel
  have hShift :
      idealColourQuadraticSymbol S R X (a+U) (b+U) - idealColourQuadraticSymbol S R X a b =
        bra a + conj (bra b) + idealColourQuadraticSymbol S R X U U := by
    simp only [idealColourQuadraticSymbol, bra, idealColourVelocityPolarBra,
      hPower a, hPower b, idealColourPower_one_add S ha hU, idealColourPower_one_add S hb hU,
      idealColourPolar_add_left S ha hU hX, idealColourPolar_add_left S hb hU hX,
      map_add, inner_add_left, inner_add_right, broad_kernel_conj hR,
      idealColourPolar_comm S X U]
    abel
  have hDiag : idealColourPolar S U U = (2 : ℂ) • datedGapPower S 2 U := by
    unfold idealColourPolar
    rw [← two_smul ℂ U, idealColourPower_smul S (2 : ℂ) 2 hU]
    norm_num
    module
  have hScalar : idealColourQuadraticSymbol S R X U U = (((pairAmp U g).im : ℝ) : ℂ) := by
    rw [hPair hU]
    dsimp only [bra]
    unfold idealColourQuadraticSymbol idealColourVelocityPolarBra
    rw [hDiag, idealColourPolar_comm S X U, inner_smul_left,
      ← broad_kernel_conj hR (idealColourPolar S U X) (datedGapPower S 1 U),
      ← broad_kernel_conj hR (datedGapPower S 2 U) (datedGapPower S 1 X)]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.mul_re,
        Complex.conj_im]
      rw [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]
      ring
  rw [hShift, hScalar, hPair ha, ← pair_conj b g, hPair hb, map_mul, Complex.conj_I]
  linear_combination (bra a + conj (bra b)) * Complex.I_sq

/-- The imaginary pairing of the polarized velocity is symmetric in the
centre and the test label. -/
theorem broad_kernel_symmetric {H : Hilbert} (S : Sectors H) (c : Constants)
    {R : Op H} (hR : IsSelfAdjoint R) {X U a : Amp}
    (hX : Amplitude X) (hU : Amplitude U) (ha : Amplitude a) :
    (pairAmp a (idealColourVelocityPolar S c R hX hU)).im =
      (pairAmp U (idealColourVelocityPolar S c R hX ha)).im := by
  have hReal (x y : H.E) : (⟪x, R y⟫_ℂ).re = (⟪y, R x⟫_ℂ).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (broad_kernel_conj hR x y)
  have hBra :
      (idealColourVelocityPolarBra S R X U a).re = (idealColourVelocityPolarBra S R X a U).re := by
    simp only [idealColourVelocityPolarBra, Complex.add_re]
    rw [hReal (datedGapPower S 1 a), hReal (datedGapPower S 1 U),
      idealColourPolar_comm S X U, idealColourPolar_comm S X a, idealColourPolar_comm S a U]
    ring
  rw [idealColourVelocityPolar_pair S c R hX hU ha, idealColourVelocityPolar_pair S c R hX ha hU]
  let k : ℂ := (-Complex.I / (c.hbar : ℂ)) * (1/2)
  have hk : k.re = 0 := by
    simp [k, Complex.div_re, Complex.mul_re]
  change (k * idealColourVelocityPolarBra S R X U a).im =
    (k * idealColourVelocityPolarBra S R X a U).im
  simp only [Complex.mul_im, hk, zero_mul, zero_add, hBra]

end QG.Scalar.Dynamics.Radiation
