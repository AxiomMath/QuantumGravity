import QG.Scalar.Fields.Returns.Gap.RareReturnGapTransport

/-! The two-creation splitting coefficient with the physical gap cutoff. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad rareGapFactor rareSplitGap_smul from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

/-- The finite physical gap filter kills the zero-gap set before any
division is applied, even at a collinear momentum pair. -/
theorem rareReturn_gapFilter_zero (cut : ShearCut) (D : RareGapCut)
    {L : ℝ} (hL : 0 < L) {z : Space3 × Space3} (hz : rareSplitGap z = 0) :
    rareGapFilter cut D L z = 0 := by
  have hs : rareSplitGap (L⁻¹ • z) = 0 := by
    rw [rareSplitGap_smul (inv_nonneg.mpr hL.le), hz, mul_zero]
  unfold rareGapFilter
  have hterm (j : ℕ) : rareGapFactor cut D (cutDyad D.first j) (L⁻¹ • z) = 0 := by
    unfold rareGapFactor
    split
    · simp [hs, cut.step.2.1 0 (by norm_num)]
    · rfl
  simp only [hterm, mul_zero, tsum_zero]

/-- The signed cubic coefficient in the two-creation row is
`1 - |k|/S - (|p|-|k+p|)/S`. With its physical cutoff and splitting
denominator it equals the canonical gap multiplier pointwise. -/
theorem rareReturn_gapOpeningKernel_of_rotation (c : Constants) (cut : ShearCut)
    (D : RareGapCut) {L : ℝ} (hL : 0 < L) (f : Amp) (z : Space3 × Space3) (i j : Axis) :
    let R := ‖z.1‖
    let v := ‖z.2‖
    let w := ‖z.1 + z.2‖
    let S := R + v + w
    rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f z i j =
      rarePairPrefactor c z i j * ((rareGapFilter cut D L z : ℂ) *
        ((((1 - R / S - (v - w) / S) / rareSplitGap z : ℝ) : ℂ) * f (z.1 + z.2) sc)) := by
  intro R v w S
  by_cases hg : rareSplitGap z = 0
  · simp [rareReturn_openingPairKernel, rareReturn_gapFilter_zero cut D hL hg]
  have hgap : R + v - w ≠ 0 := hg
  have hS : S ≠ 0 := by
    intro h
    have hR : 0 ≤ R := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have hw : 0 ≤ w := norm_nonneg _
    apply hgap
    change R + v + w = 0 at h
    linarith
  have he : (1 - R / S - (v - w) / S) / (R + v - w) =
      1 / (R + v - w) - 1 / S := by
    field_simp [hgap, hS]
    dsimp only [S]
    ring
  change rareReturn_openingPairKernel c 0 (rareGapFilter cut D L) f z i j =
      rarePairPrefactor c z i j * ((rareGapFilter cut D L z : ℂ) *
        ((((1 - R / S - (v - w) / S) / (R + v - w) : ℝ) : ℂ) * f (z.1 + z.2) sc))
  rw [he]
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    zero_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  rfl

end QG.Scalar.Fields
