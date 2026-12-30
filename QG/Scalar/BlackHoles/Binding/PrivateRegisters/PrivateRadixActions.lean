import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadix
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentSign
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellMate
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedBaseCut

/-! Compatibility of radix reindexing with cuts and symmetries of moving-cell states. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Canonical.MovingProduct (Cell)
open scoped Classical

namespace QG.Scalar.Binding.PrivateRadix

open MovingCellCoefficients (Base State raw)
open MovingCellInternal (Allowed)
open private raw_allowed state_raw from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadix

private theorem state_ext {a : Cell} {c : Constants} {first N : ℕ}
    {u v : State a c first N}
    (h : ∀ n (i : Allowed N) (σ : Spins n),
      (fun w : Base × Shell n => raw u n i.val w.1 w.2 σ) =ᵐ[volume]
        fun w => raw v n i.val w.1 w.2 σ) : u = v := by
  apply lp.ext
  funext q
  obtain ⟨n, i⟩ := q
  apply Subtype.ext
  apply Lp.ext
  have hs (σ : Spins n) := h n i σ
  simp only [raw_allowed] at hs
  filter_upwards [ae_all_iff.mpr hs] with w hw
  exact PiLp.ext fun σ => hw σ

variable {a : Cell} {c : Constants} {first N M : ℕ} (hN : 0 < N) (hM : 0 < M)

set_option maxHeartbeats 1200000

private theorem state_ext_reindexed {u : State a c first N} {v : State a c first M}
    (h : ∀ n (i : Allowed N) (σ : Spins n),
      (fun w : Base × Shell n => raw u n i.val w.1 w.2 σ) =ᵐ[volume]
        fun w => raw v n (labels hN hM i).val w.1 w.2 σ) : state a c first hN hM u = v := by
  refine state_ext (a := a) (c := c) (first := first) (N := M) fun n j σ => ?_
  obtain ⟨i, rfl⟩ := (labels hN hM).surjective j
  rw [state_raw a c first hN hM u n i]
  exact h n i σ

/-- The total momentum cut is independent of the internal radix. -/
theorem state_input_momentum {S : Set Space3} (hS : MeasurableSet S) (v : State a c first N) :
    state a c first hN hM (MovingAttachmentMomentum.input hS v) =
      MovingAttachmentMomentum.input hS (state a c first hN hM v) := by
  refine state_ext_reindexed hN hM fun n i σ => ?_
  have hr := MovingAttachmentMomentum.input_raw hS (state a c first hN hM v) n (labels hN hM i).val σ
  rw [state_raw a c first hN hM v n i] at hr
  exact (MovingAttachmentMomentum.input_raw hS v n i.val σ).trans hr.symm

/-- A measurable base event cuts the same coefficients in either radix. -/
theorem state_input_base_cut {Z : Set Base} (hZ : MeasurableSet Z) (v : State a c first N) :
    state a c first hN hM (OccupiedBaseCut.input hZ v) =
      OccupiedBaseCut.input hZ (state a c first hN hM v) := by
  refine state_ext_reindexed hN hM fun n i σ => ?_
  have hr := OccupiedBaseCut.input_raw hZ (state a c first hN hM v) n (labels hN hM i).val σ
  rw [state_raw a c first hN hM v n i] at hr
  exact (OccupiedBaseCut.input_raw hZ v n i.val σ).trans hr.symm

/-- Reindexing before conjugate reflection agrees with reindexing in the mate cell. -/
theorem state_input_mate (v : State a c first N) :
    state a.mate c first hN hM (MovingCellMate.input v) =
      MovingCellMate.input (state a c first hN hM v) := by
  refine state_ext_reindexed hN hM fun n i σ => ?_
  have hr := MovingCellMate.input_raw (state a c first hN hM v) n (labels hN hM i).val σ
  rw [state_raw a c first hN hM v n i] at hr
  exact (MovingCellMate.input_raw v n i.val σ).trans hr.symm

/-- The hard and travelling sign factors are independent of the internal radix. -/
theorem state_input_sign (v : State a c first N) :
    state a c first hN hM (MovingAttachmentSign.input v) =
      MovingAttachmentSign.input (state a c first hN hM v) := by
  refine state_ext_reindexed hN hM fun n i σ => ?_
  have hr := MovingAttachmentSign.input_raw (state a c first hN hM v) n (labels hN hM i).val σ
  rw [state_raw a c first hN hM v n i] at hr
  exact (MovingAttachmentSign.input_raw v n i.val σ).trans hr.symm

end QG.Scalar.Binding.PrivateRadix
