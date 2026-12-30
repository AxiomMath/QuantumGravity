import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QG.Scalar.Measurements.Stations.Cells.StationCellPolynomial

/-! The scaled cell recurrence, organized by degree in the angular eigenvalue. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The coefficients entering the scaled transverse wave recurrence. -/
structure StationCellWave where
  width : ℝ
  jac : ℝ → ℝ
  rate : ℝ → ℝ
  potential : ℕ → Bool → ℝ → ℝ

namespace StationCellWave

variable (W : StationCellWave)

/-- The polynomial coefficients of the source at transverse order `j`. -/
def source (j : ℕ) (H : Fin (j + 1) → ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  W.jac x * ∑ i : Fin (j + 1), (j.choose i.val : ℝ) * W.width ^ (j + 2 - i.val) *
    stationCellProduct (W.potential (j - i.val) false x) (W.potential (j - i.val) true x)
      (fun l => H i l x) k

/-- Transverse jets in the scaled coordinate, with the primitive anchored
at the left endpoint of the cell. -/
def jet (W : StationCellWave) (f : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, k => if k = 0 then f else 0
  | j + 1, k => fun x => (-(1 / 2 : ℝ)) * W.rate x * deriv (W.jet f j k) x +
    (1 / 2 : ℝ) * ∫ y in (-(1 / 2 : ℝ))..x,
      W.source j (fun i => W.jet f i.val) k y
termination_by j _ => j
decreasing_by
  · exact Nat.lt_succ_self j
  · exact i.isLt

/-- The source formed from the jets of the input profile. -/
def load (f : ℝ → ℝ) (j : ℕ) :=
  W.source j (fun i => W.jet f i.val)

/-- The load moment across the full scaled cell. -/
def moment (f : ℝ → ℝ) (j k : ℕ) :=
  ∫ y in (-(1 / 2 : ℝ))..(1 / 2), W.load f j k y

theorem jet_zero (f : ℝ → ℝ) (k : ℕ) : W.jet f 0 k = if k = 0 then f else 0 := by
  rw [jet]

theorem jet_succ (f : ℝ → ℝ) (j k : ℕ) :
    W.jet f (j + 1) k = fun x => (-(1 / 2 : ℝ)) * W.rate x * deriv (W.jet f j k) x +
      (1 / 2 : ℝ) * ∫ y in (-(1 / 2 : ℝ))..x, W.load f j k y := by
  rw [jet, load]

private theorem source_zero_of_lt (j : ℕ) {H : Fin (j + 1) → ℕ → ℝ → ℝ} {k : ℕ}
    (hk : j + 1 < k) (hH : ∀ (i : Fin (j + 1)) (l : ℕ), i.val < l → H i l = 0) :
    W.source j H k = 0 := by
  funext x
  have hTerm (i : Fin (j + 1)) :
      stationCellProduct (W.potential (j - i.val) false x) (W.potential (j - i.val) true x)
        (fun l => H i l x) k = 0 := by
    have hi : i.val + 1 < k := (Nat.succ_le_of_lt i.isLt).trans_lt hk
    refine stationCellProduct_zero _ _ _ hi ?_
    intro l hl
    rw [hH i l hl, Pi.zero_apply]
  simp [source, hTerm]

/-- The jet at transverse order `j` has angular degree at most `j`. -/
theorem jet_zero_of_lt (f : ℝ → ℝ) {j k : ℕ} (h : j < k) : W.jet f j k = 0 := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    cases j with
    | zero => simp [jet_zero, Nat.ne_of_gt h]
    | succ j =>
      have hJet : W.jet f j k = 0 := ih j (Nat.lt_succ_self j) (by omega)
      have hLoad : W.load f j k = 0 :=
        W.source_zero_of_lt j h fun i _ hi => ih i.val i.isLt hi
      funext x
      simp [jet_succ, hJet, hLoad, deriv_zero]

/-- The affine potential raises the load degree by at most one. -/
theorem load_zero_of_lt (f : ℝ → ℝ) {j k : ℕ} (h : j + 1 < k) : W.load f j k = 0 :=
  W.source_zero_of_lt j h fun _ _ hi => W.jet_zero_of_lt f hi

end StationCellWave


end QG.Scalar.Measurements.Stations
