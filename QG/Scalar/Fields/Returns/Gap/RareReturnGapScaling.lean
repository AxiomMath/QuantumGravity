import QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
import QG.Scalar.Fields.Returns.Gap.RareReturnBareScaling

/-! Exact lab-to-comoving scaling of the one-to-two gap row. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private rarePairPrefactor_scale from QG.Scalar.Fields.Returns.Gap.RareReturnBareScaling
open private rareSplitGap_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-- Under the two-leg unitary dilation, the laboratory splitting coefficient
acting on the unitary dilation of one incident scalar has the factor
`L⁻¹` on the comoving gap row. Here the laboratory coefficient has
`L²` because the two-leg wave dilation itself carries `L³`. -/
theorem rareReturn_gapOpening_single_scale (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L : ℝ} (hL : 0 < L) (f : Amp) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) (dilate L f) z i j =
      ((L^2 : ℝ) : ℂ) * rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f (L • z) i j := by
  let l := z.1 + z.2
  let s := ‖z.1‖ + ‖z.2‖ + ‖l‖
  let δ := rareSplitGap z
  have hl : (L • z).1 + (L • z).2 = L • l := by
    simp only [Prod.smul_fst, Prod.smul_snd, l, smul_add]
  have hs : ‖(L • z).1‖ + ‖(L • z).2‖ + ‖(L • z).1 + (L • z).2‖ = L * s := by
    rw [hl]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hL.le, s]
    ring
  have hCut : rareGapFilter cut D L (L • z) = rareGapFilter cut D 1 z := by
    simp only [rareGapFilter, inv_one, one_smul, smul_smul, inv_mul_cancel₀ hL.ne']
  have hpow : L^2 * L^(1/2 : ℝ) = L * L^(3/2 : ℝ) := by
    have he : L * L^(1/2 : ℝ) = L^(3/2 : ℝ) := by
      calc
        _ = L^(1 : ℝ) * L^(1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL]; norm_num
    rw [pow_two, mul_assoc, he]
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
    hCut, rarePairPrefactor_scale c hL, dilate]
  rw [hs]
  change rarePairPrefactor c z i j * ((rareGapFilter cut D 1 z : ℂ) *
      ((1 / (δ : ℂ) - 1 / (s : ℂ)) * ((L^(3/2 : ℝ) : ℝ) * f (L • l) sc))) =
    ((L^2 : ℝ) : ℂ) * (((L^(1/2 : ℝ) : ℝ) : ℂ) * rarePairPrefactor c z i j *
      ((rareGapFilter cut D 1 z : ℂ) *
        ((1 / (rareSplitGap (L • z) : ℂ) - 1 / ((L*s : ℝ) : ℂ)) *
          f ((L • z).1 + (L • z).2) sc)))
  rw [hl, rareSplitGap_smul hL.le]
  have hPowC : ((L^2 : ℝ) : ℂ) * ((L^(1/2 : ℝ) : ℝ) : ℂ) =
      (L : ℂ) * ((L^(3/2 : ℝ) : ℝ) : ℂ) := by exact_mod_cast hpow
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
  calc
    _ = ((L : ℂ) * ((L^(3/2 : ℝ) : ℝ) : ℂ)) *
      (rarePairPrefactor c z i j * ((rareGapFilter cut D 1 z : ℂ) *
        (((δ : ℂ)⁻¹ * (L : ℂ)⁻¹ - (s : ℂ)⁻¹ * (L : ℂ)⁻¹) * f (L • l) sc))) := by
      calc
        _ = ((L : ℂ) * (L : ℂ)⁻¹) *
          (rarePairPrefactor c z i j * ((rareGapFilter cut D 1 z : ℂ) *
            (((δ : ℂ)⁻¹ - (s : ℂ)⁻¹) * ((L^(3/2 : ℝ) : ℝ) * f (L • l) sc)))) := by
          simp only [mul_inv_cancel₀ hLC, one_mul, div_eq_mul_inv]
        _ = _ := by ring
    _ = _ := by
      rw [← hPowC]
      dsimp only [δ]
      ring

end QG.Scalar.Fields
