import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickBilateralReadout
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShiftProjection

/-! The real reference row represented by the literal retained gated lift. -/

noncomputable section

open Filter MeasureTheory QG.Boson QG.ScalarModel
open scoped Classical ComplexConjugate
open QG.Scalar.Evaporation.TerminalShiftProjection

namespace QG.Scalar.Laboratory

/-- The actual lift is the representative of a real white reference row,
with its original scalar rotation convention. -/
def whiteWickReferenceRow (f : Amp) (hf : Amplitude f) (hm : realMate f = f) : realFrameSpace :=
  realFrameOfAmp f ⟨hf, EventuallyEq.of_eq hm⟩

theorem whiteWickReferenceRow_rep {f : Amp} (hf : Amplitude f) (hm : realMate f = f) :
    frameRep (whiteWickReferenceRow f hf hm) =ᵐ[volume] f :=
  realFrameOfAmp_rep _ _

/-- In the exact convention of the corrected compact list, the ideal
momentum amplitude generates twice the real white reference row. -/
theorem whiteWickReferenceRow_shift {f : Amp} (hf : Amplitude f) (hm : realMate f = f) :
    shift (Complex.I • undoScalar f) = (2 : ℝ) • whiteWickReferenceRow f hf hm := by
  apply Subtype.ext
  apply frameRep_ext
  have hValid := amplitude_smul Complex.I (undo_valid hf)
  refine (shift_rep hValid).trans (EventuallyEq.trans ?_
    ((frameRep_smul (2 : ℂ) (whiteWickReferenceRow f hf hm)).trans
      ((whiteWickReferenceRow_rep hf hm).const_smul (2 : ℂ))).symm)
  apply EventuallyEq.of_eq
  rw [shiftAmp, ← undo_smul, rotate_undo, mate_smul_apply, hm, Complex.conj_I]
  funext k a
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul]
  linear_combination (-2 * f k a) * Complex.I_sq

/-- The physical factor of two does not alter the finite reference
projection onto the retained white directions. -/
theorem whiteWickReferenceRow_projection {ι : Type*} [Fintype ι] (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) (hm : ∀ i, realMate (f i) = f i) :
    projection (fun i => shift (Complex.I • undoScalar (f i))) =
      projection (fun i => whiteWickReferenceRow (f i) (hf i) (hm i)) := by
  classical
  let r (i : ι) := whiteWickReferenceRow (f i) (hf i) (hm i)
  have hShift :
      (fun i => shift (Complex.I • undoScalar (f i))) = fun i => (2 : ℝ) • r i :=
    funext fun i => whiteWickReferenceRow_shift (hf i) (hm i)
  have hSpan : shiftSpan (fun i => (2 : ℝ) • r i) = shiftSpan r := by
    rw [shiftSpan_eq_span, shiftSpan_eq_span]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      have hMem : (2 : ℝ) • r i ∈ Submodule.span ℝ (Set.range (fun i => (2 : ℝ) • r i)) :=
        Submodule.subset_span (Set.mem_range_self i)
      have hScaled := Submodule.smul_mem _ (1 / 2 : ℝ) hMem
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hScaled
      exact hScaled
  unfold projection
  simp_rw [hShift, hSpan]
  rfl

end QG.Scalar.Laboratory
