import QG.Approximation.Regulators.BandLower
import QG.Oscillator.BandFloor

/-! Exact shifted form on the band and the permanent triplet of constants, independent of both the shape box and the subsequent polynomial fits. -/

noncomputable section
open Finset
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {n r : ℕ} {σ : Fin n → ℂ} {f : Occupation n → ℂ}
    {B : QG.Oscillator.Entries n} {δ : ℝ}

def raisedReference (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n) (f : Occupation n → ℂ) :=
  QG.Oscillator.reference (bandSlope r δ) (raisedMatrix r δ B f)

theorem reference_form (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n) (f u : Occupation n → ℂ) :
    (finiteMatrixForm (lowBand n r) (raisedReference r δ B f) u u).re =
      (finiteMatrixForm (lowBand n r) B u u).re +
        bandEnergy r δ * bandMass r u + δ * (bandMass r u - ‖bandPair r f u‖^2) := by
  have hs : (∑ j ∈ lowBand n r, bandSlope r δ * (level j : ℝ) * ‖u j‖^2) +
      (∑ j ∈ lowBand n r, bandIncrement r δ (level j) * ‖u j‖^2) =
      (bandEnergy r δ + δ) * bandMass r u := by
    rw [← sum_add_distrib,bandMass,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold bandIncrement
    ring
  rw [raisedReference,finiteMatrixForm_reference_re,raised_form]
  linarith only [hs]

theorem reference_row (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n)
    (f u : Occupation n → ℂ) (i : Occupation n) (hi : i ∈ lowBand n r) :
    (∑ j ∈ lowBand n r, raisedReference r δ B f i j * u j) -
      (bandEnergy r δ : ℂ) * u i =
      (∑ j ∈ lowBand n r, B i j * u j) + (δ:ℂ) * (u i - f i * bandPair r f u) := by
  have ht : ∑ j ∈ lowBand n r, diagEntry (fun m => bandSlope r δ * level m) i j * u j =
      ((bandSlope r δ * level i : ℝ) : ℂ) * u i := by
    simp [diagEntry,ite_mul,mem_lowBand.mp hi]
  simp only [raisedReference,QG.Oscillator.reference,Pi.add_apply,add_mul,sum_add_distrib]
  rw [ht,raised_row r δ B f u i hi,bandIncrement]
  push_cast
  ring

theorem BandInput.reference_eigen (h : BandInput σ r B f) (δ : ℝ)
    (i : Occupation n) (hi : i ∈ lowBand n r) :
    ∑ j ∈ lowBand n r, raisedReference r δ B f i j * f j = (bandEnergy r δ : ℂ) * f i := by
  rw [← sub_eq_zero,reference_row r δ B f f i hi,h.kills i hi,h.self]
  ring

theorem BandInput.reference_lower (h : BandInput σ r B f) (hδ : 0 < δ)
    (u : Occupation n → ℂ) :
    bandEnergy r δ * bandMass r u + bandGap r δ * (bandMass r u - ‖bandPair r f u‖^2) ≤
      (finiteMatrixForm (lowBand n r) (raisedReference r δ B f) u u).re := by
  rw [reference_form]
  exact add_le_add (le_add_of_nonneg_left (h.positive u))
    (mul_le_mul_of_nonneg_right (bandGap_le r hδ) (h.cauchy u))

end QG.Approximation
