import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral

/-! `sp:II:letters`. Keep the square sum below the same momentum cut as the improved
two-removal estimate. Spectator legs above the cut can include the five hard scalars or the
high TT marker. -/

noncomputable section
open Set MeasureTheory
open QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Fields

set_option autoImplicit false

def clippedSquareLeg (ħ : ℝ) (k : Space3) : ℝ :=
  if ‖k‖ ≤ 2 then (ħ * ‖k‖)^2 else 0

theorem clippedSquareLeg_measurable (ħ : ℝ) : Measurable (clippedSquareLeg ħ) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (by fun_prop) measurable_const

def clippedSquare (ħ : ℝ) : ShellObservable ℝ :=
  sharpAdditiveObservable _ (clippedSquareLeg_measurable ħ)

def clippedSquareSpectrum {H : Hilbert} (S : Sectors H) (ħ : ℝ) : Spectrum H :=
  (clippedSquare ħ).spectral S

theorem clippedSquare_nonneg (ħ : ℝ) {n : ℕ} (k : Shell n) :
    0 ≤ (clippedSquare ħ).value n k := by
  change 0 ≤ ∑ i, clippedSquareLeg ħ (k i)
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [clippedSquareLeg]
  split <;> positivity

theorem clippedSquare_le {ħ : ℝ} (hħ : 0 ≤ ħ) {n : ℕ} (k : Shell n) :
    (clippedSquare ħ).value n k ≤ 2*ħ*(freeTotal ħ k).1 := by
  rw [freeTotal_time,Finset.mul_sum]
  change (∑ i, clippedSquareLeg ħ (k i)) ≤ _
  apply Finset.sum_le_sum
  intro i _
  unfold clippedSquareLeg
  split
  · rename_i hi
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hi hħ).trans_eq
      (mul_comm ..)) (by positivity)
  · positivity

theorem clippedSquare_positive {H : Hilbert} (S : Sectors H) (ħ : ℝ) :
    (clippedSquareSpectrum S ħ).nonnegative := by
  ext v
  change ((clippedSquare ħ).spectral S).P (Iio 0) v = 0
  apply S.ext
  intro n
  filter_upwards [(clippedSquare ħ).spectral_event S (Iio 0) measurableSet_Iio n v,
    S.wave_smul n (0 : ℂ) v] with k h hz
  rw [show (0 : H.E) = (0 : ℂ) • v by simp,hz,zero_smul,h]
  exact ite_eq_right (not_lt.mpr (clippedSquare_nonneg ħ k))

end QG.Scalar.Fields
