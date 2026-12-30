import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDigitCode
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh

/-! An explicit active cell at every sufficiently large dyad, with the physical digit
isometry for either sign and either parity. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.MovingDigitCells

/-- At radius `R = 2 ^ j`, choose the mesh index `R ^ 3`. -/
def cell (j : ℕ) (positive parity : Bool) : Cell := ⟨j, positive, parity, (2 ^ j) ^ 3⟩

@[simp] theorem cell_dyad (j : ℕ) (positive parity : Bool) : (cell j positive parity).dyad = j := rfl

@[simp] theorem cell_mate (j : ℕ) (positive parity : Bool) :
    (cell j positive parity).mate = cell j (!positive) parity := rfl

/-- The same reserve scale is used for all four sign and parity choices. -/
theorem scaleIndex_eq (j : ℕ) (positive parity positive' parity' : Bool) :
    (cell j positive parity).scaleIndex = (cell j positive' parity').scaleIndex := rfl

private theorem radius_pos (j : ℕ) : 0 < r j := by
  unfold r
  positivity

private theorem index_mul_step (j : ℕ) (positive parity : Bool) :
    ((cell j positive parity).index : ℝ) * (r j) ^ (-2 : ℝ) = r j := by
  have hR := radius_pos j
  change ((((2 : ℕ) ^ j) ^ 3 : ℕ) : ℝ) * (r j) ^ (-2 : ℝ) = r j
  push_cast
  change (r j) ^ (3 : ℕ) * (r j) ^ (-2 : ℝ) = r j
  rw [← Real.rpow_natCast (r j) 3, ← Real.rpow_add hR]
  norm_num

theorem lower_edge (j : ℕ) (positive parity : Bool) :
    edge (cell j positive parity) (cell j positive parity).index = 6 * r j / 5 := by
  unfold edge
  rw [cell_dyad, index_mul_step]
  have hR := radius_pos j
  rw [min_eq_right (by linarith)]
  ring

theorem upper_edge (j : ℕ) (positive parity : Bool) :
    edge (cell j positive parity) ((cell j positive parity).index + 1) =
      min (21 * r j / 10) (6 * r j / 5 + (r j) ^ (-2 : ℝ)) := by
  unfold edge
  rw [cell_dyad, Nat.cast_add, Nat.cast_one, add_mul, index_mul_step, one_mul]
  congr 1
  ring

theorem band_nonempty (j : ℕ) (positive parity : Bool) : (cell j positive parity).band.Nonempty := by
  rw [Cell.band, Set.nonempty_Ico, lower_edge, upper_edge]
  have hR := radius_pos j
  exact lt_min (by linarith) (by linarith [Real.rpow_pos_of_pos hR (-2 : ℝ)])

theorem mid_mem (j : ℕ) (positive parity : Bool) :
    (cell j positive parity).mid ∈ Ioo (r j / 4) (3 * r j) := by
  have hR := radius_pos j
  have hband := Set.nonempty_Ico.mp (band_nonempty j positive parity)
  rw [lower_edge, upper_edge] at hband
  rw [Cell.mid, lower_edge, upper_edge]
  have hupper := min_le_left (21 * r j / 10) (6 * r j / 5 + (r j) ^ (-2 : ℝ))
  exact ⟨by linarith, by linarith⟩

theorem eventually_eligible (first : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ positive parity : Bool,
      (cell j positive parity).mid ∈ Ioo (r j / 4) (3 * r j) ∧
      first ≤ (cell j positive parity).scaleIndex ∧ (cell j positive parity).band.Nonempty := by
  filter_upwards [MovingMesh.eventually_scaleIndex_ge first] with j hfirst positive parity
  exact ⟨mid_mem j positive parity, hfirst (cell j positive parity) rfl, band_nonempty j positive parity⟩

theorem tendsto_scaleIndex (positive parity : Bool) :
    Tendsto (fun j => (cell j positive parity).scaleIndex) atTop atTop :=
  tendsto_atTop.2 fun first => (eventually_eligible first).mono fun _ h => (h positive parity).2.1

/-- The nonempty band is the one of the chart used in the active row. -/
def activeCell (j : ℕ) (positive parity : Bool) :
    MovingFillingFamilies.ActiveCell (cell j positive parity).scaleIndex :=
  ⟨cell j positive parity, rfl, band_nonempty j positive parity⟩

section PhysicalCode

open MovingDigitSupply (digits)
open MovingRowSet (Supply Charts row attachment)

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C τ : ℝ}
  (S : Supply p M.first C τ) (F : Charts x S) (j : ℕ) (positive parity : Bool)
  (hfirst : M.first ≤ (cell j positive parity).scaleIndex)

theorem row_eq_active :
    row S F (cell j positive parity) = MovingRowSet.activeRow S F hfirst (activeCell j positive parity) :=
  MovingRowSet.row_eq_active S F hfirst (activeCell j positive parity)

/-- The digit register embeds into the physical attachment of the selected
sign and parity at this dyad. -/
def code : Iso (Dits (digits (cell j positive parity).scaleIndex)) x.H :=
  MovingDigitCode.code S F (cell j positive parity) (mid_mem j positive parity) hfirst
    (band_nonempty j positive parity)

theorem code_range : range (code S F j positive parity hfirst) ⊆
    range (attachment x S (cell j positive parity)) :=
  MovingDigitCode.code_range_attachment S F (cell j positive parity) (mid_mem j positive parity) hfirst
    (band_nonempty j positive parity)

theorem eventually_code : ∀ᶠ j : ℕ in atTop, ∀ positive parity : Bool,
    ∃ hfirst : M.first ≤ (cell j positive parity).scaleIndex,
      range (code S F j positive parity hfirst) ⊆ range (attachment x S (cell j positive parity)) := by
  filter_upwards [eventually_eligible M.first] with j hj positive parity
  exact ⟨(hj positive parity).2.1,
    code_range S F j positive parity (hj positive parity).2.1⟩

end PhysicalCode

end QG.Scalar.Binding.MovingDigitCells
