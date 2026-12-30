import QG.Scalar.Laboratory.Controls.LabFrameOccupation
import QG.Scalar.Laboratory.Controls.LabFramePlancherel

/-! The selected and original Fock norms control the normalized position frame. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {j : ℕ}

/-- The normalized position frame has the selected Fock norm in the
disjoint-band regime. -/
theorem labels_atFrame_l2_eq_selected (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j) :
    MemLp (D.atFrame v) 2 volume ∧
      eLpNorm (D.atFrame v) 2 volume = ENNReal.ofReal ‖D.U v‖ := by
  obtain ⟨hm, he⟩ := labels_atFrame_plancherel D v
  refine ⟨hm, ?_⟩
  rw [← ofReal_lpNorm hm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  norm_num
  rw [he, labels_momentum_sq_eq_selected D v hj, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ofReal_norm _

/-- The normalized position frame is bounded by the original Fock norm
in the disjoint-band regime. -/
theorem labels_atFrame_l2_le (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j) :
    MemLp (D.atFrame v) 2 volume ∧
      eLpNorm (D.atFrame v) 2 volume ≤ ENNReal.ofReal ‖v‖ := by
  obtain ⟨hm, he⟩ := labels_atFrame_l2_eq_selected D v hj
  exact ⟨hm, he.le.trans (ENNReal.ofReal_le_ofReal (labels_selection_norm_le D v))⟩

/-- The forward frame bound in the norm of its actual Hilbert (L^2) space. -/
theorem labels_atFrame_toLp_norm_le (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j)
    (hv : MemLp (D.atFrame v) 2 volume) : ‖hv.toLp (D.atFrame v)‖ ≤ ‖v‖ := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (labels_atFrame_l2_le D v hj).2

end QG.Scalar.Laboratory
