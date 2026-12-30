import QG.Scalar.Scattering.Transport.FieldSlotAction
import QG.Scalar.Scattering.Transport.FieldAction
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Finite angular transport on the L² columns used by the lower clock. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {m l n : ℕ}

def fieldPackets (c : Constants) (m n : ℕ) :
    Submodule ℂ (ℝ → LowerClockCartesianL2 m n) :=
  Submodule.span ℂ {u | ∃ π : SignedPhasePartition (2+m+n), FieldMany π ∧
    ∃ v : LowerClockCartesianL2 m n, u = fun t => fieldSlotPhase c π t v}

theorem fieldPackets_mem (c : Constants) {π : SignedPhasePartition (2+m+n)} (hp : FieldMany π)
    (u : LowerClockCartesianL2 m n) :
    (fun t => fieldSlotPhase c π t u) ∈ fieldPackets c m n :=
  Submodule.subset_span ⟨π,hp,u,rfl⟩

theorem FieldAction.packets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {out : Bool} {Q : Submodule ℂ (ℝ → F)} {T : LowerClockCartesianL2 m n →L[ℂ] F}
    (h : ∀ π : SignedPhasePartition (2+m+n), FieldMany π → ∀ v : LowerClockCartesianL2 m n,
      (fun t => T (fieldSlotPhase c π t v)) ∈ fieldClose out Q) :
    FieldAction out (fieldPackets c m n) Q T := by
  apply FieldAction.span
  rintro _ ⟨π,hp,v,rfl⟩
  exact h π hp v

theorem fieldPackets_slot (p : Packets x) (K : KernelRS (2+m) (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ} (hC : LowerClockSlotAbsoluteBound p K n i j C)
    (out : Bool) :
    FieldAction out (fieldPackets c m n) (fieldPackets c l n)
      (fieldSlotOperator p K n i j (lowerClock_slotBound_of_absolute p K n i j hC)) := by
  apply FieldAction.packets
  intro π hp v
  rcases fieldSlotAction p K i j hC hp v with h | ⟨ρ,hρ,h⟩
  · exact fieldClose_zero _ (h.mono_left (times_le_cocompact out))
  · rw [funext h]
    exact fieldClose_base _ (fieldPackets_mem _ hρ _)

end QG.Scalar.Scattering
