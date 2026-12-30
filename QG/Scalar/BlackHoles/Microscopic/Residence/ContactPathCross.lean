import QG.Scalar.BlackHoles.Microscopic.Residence.ContactOrthogonality
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathCross

/-! The actual contact columns satisfy the strict-path cross-trace hypothesis. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)

/-- A contact word with an admissible debit and its fixed destination.
The debit bound prevents truncated subtraction from identifying overdrawn words. -/
def ContactPathWord {cap : ℕ} (u v : Fin (cap + 1)) :=
  {α : IdleLaw.Word // index α ≤ u.val ∧ u.val - index α = v.val}

/-- The unmixed actual contact column in the canonical receiving addresses. -/
def contactPathMatrix {cap : ℕ} (u v : Fin (cap + 1)) (α : ContactPathWord u v) :
    Matrix (Fin (dimension d v.val)) (Fin (dimension d u.val)) ℂ :=
  Matrix.of fun k r => IdleLaw.amplitude D F u.val r.val (v.val, k.val, α.val)

theorem contactPathMatrix_crossTrace_zero {cap : ℕ} (u v : Fin (cap + 1))
    (α β : ContactPathWord u v) (hneq : α ≠ β) :
    Matrix.trace ((contactPathMatrix D F u v β)ᴴ * contactPathMatrix D F u v α) = 0 := by
  have ha := α.property
  have hb := β.property
  have hdebit : index β.val = index α.val := by omega
  have hword : β.val ≠ α.val := fun heq => hneq (Subtype.ext heq.symm)
  have h := common_target_trace_zero D F (m := u.val) hdebit hword
  rw [hb.2] at h
  exact h

/-- The actual canonical contact histories of different words have zero
mean cross term at a common terminal energy, with one Haar draw per level. -/
theorem contactPath_cross_eq_zero {cap : ℕ} {start finish : Fin (cap + 1)}
    (p q : StrictMixerPath ContactPathWord start finish) (hneq : p ≠ q)
    (ρ : Matrix (Fin (dimension d start.val)) (Fin (dimension d start.val)) ℂ) :
    (∫ z, Matrix.trace (p.amplitude (contactPathMatrix D F) z * ρ *
      (q.amplitude (contactPathMatrix D F) z)ᴴ)
      ∂mixerTupleHaar (fun j : Fin (cap + 1) => dimension d j.val)) = 0 :=
  StrictMixerPath.integral_cross_eq_zero (contactPathMatrix D F)
    (contactPathMatrix_crossTrace_zero D F) p q hneq ρ

end QG.Scalar.Microscopic
