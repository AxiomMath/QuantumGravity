import QG.Approximation.Regulators.BandForms

/-! The reference extension on every occupation has an exact bottom. On the band the correction to the slope is positive definite by a fixed margin. -/

noncomputable section
open Finset
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {n r : ℕ} {σ : Fin n → ℂ} {f : Occupation n → ℂ}
    {B : QG.Oscillator.Entries n} {δ : ℝ}

theorem bandIncrement_lower (hδ : 0 < δ) {j : ℕ} (hj : j ≤ r) :
    bandGap r δ + δ ≤ bandIncrement r δ j := by
  have hb := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (bandSlope_pos r hδ).le
  unfold bandGap bandIncrement bandEnergy
  linarith

namespace BandInput
variable (h : BandInput σ r B f)
include h

theorem raised_lower (hδ : 0 < δ) (u : Occupation n → ℂ) :
    bandGap r δ * bandMass r u ≤
      (finiteMatrixForm (lowBand n r) (raisedMatrix r δ B f) u u).re := by
  have hb : (bandGap r δ + δ) * bandMass r u ≤
      ∑ j ∈ lowBand n r, bandIncrement r δ (level j) * ‖u j‖^2 := by
    rw [bandMass,mul_sum]
    exact sum_le_sum fun _ hj => mul_le_mul_of_nonneg_right
      (bandIncrement_lower hδ (mem_lowBand.mp hj)) (sq_nonneg _)
  rw [raised_form]
  linarith only [hb,h.positive u,mul_nonneg hδ.le (h.cauchy u)]

theorem raised_nonneg (hδ : 0 < δ) (u : Occupation n → ℂ) :
    0 ≤ (finiteMatrixForm (lowBand n r) (raisedMatrix r δ B f) u u).re :=
  (mul_nonneg (bandGap_pos r hδ).le
    (sum_nonneg (fun _ _ => sq_nonneg _))).trans (h.raised_lower hδ u)

end BandInput
end QG.Approximation
