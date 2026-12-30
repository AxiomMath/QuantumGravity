import QG.Scalar.Integration.Propagation.RegisteredShiftExtract
import QG.Scalar.Integration.Propagation.RegisteredShiftShapes
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardRetained

/-! `sp:II:price-conditions` and the moment estimates in Volume V. Read the original five
or six hard momenta on the reserved patches, even with spectator legs. The spin and energy
fraction tests are in responseOldHardTest. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Boson Fields
open QG.Scalar.Binding (vacancyFrameFive vacancyFrameSix)
open QG.Scalar.Dynamics.Radiation (ShiftExterior responseRetainedPatchAt impulseHardThreshold)

set_option autoImplicit false
set_option maxHeartbeats 600000

local notation "S₅" => retainedShapes vacancyFrameFive.toVacancyOrbitFamily
local notation "S₆" => retainedShapes vacancyFrameSix.toVacancyOrbitFamily

variable {c : Constants} {T : ℝ}

/-- Below-threshold spectators do not enter either normalized shape. -/
private theorem retain_comp {l n : ℕ} (e : Fin l ↪ Fin n) (k : Shell n)
    (cover : ∀ i, T < frequency c (k i) → ∃ j, e j = i) :
    (extract c T S₅ k ∨ extract c T S₆ k) ↔
      extract c T S₅ (k ∘ e) ∨ extract c T S₆ (k ∘ e) :=
  or_congr (extract_comp_iff c T S₅ e k cover) (extract_comp_iff c T S₆ e k cover)

/-- The actual threshold and the same disjoint label families at every
retained row. The observable records only the shape part of the test. -/
def patch (c : Constants) (C : ℝ) : SpinShellObservable (ResponseRetainedRow → Prop) where
  value k _ i :=
    let T := impulseHardThreshold C ((2 : ℝ)^i.2.2)
    extract c T S₅ k ∨ extract c T S₆ k
  measurable := by
    intro n σ
    apply Measurable.of_eval
    intro i
    let T := impulseHardThreshold C ((2 : ℝ)^i.2.2)
    exact (extract_measurable c T (retainedShapes_measurable vacancyFrameFive.toVacancyOrbitFamily)).or
      (extract_measurable c T (retainedShapes_measurable vacancyFrameSix.toVacancyOrbitFamily))
  perm π k _ := by
    funext i
    exact propext (retain_comp π.toEmbedding k (fun j _ => ⟨π.symm j, π.apply_symm_apply j⟩)).symm
  tt _ _ _ _ _ := rfl

/-- All three exterior tests hold at the exact separating frequency,
including the conversion deleting a whole block of low legs. -/
theorem patch_exterior (c : Constants) (C : ℝ) (i : ResponseRetainedRow) :
    ShiftExterior c (impulseHardThreshold C ((2 : ℝ)^i.2.2))
      (responseRetainedPatchAt (patch c C) i) := by
  let T := impulseHardThreshold C ((2 : ℝ)^i.2.2)
  constructor
  · intro n R k σ τ _
    have rotate {m : ℕ} (F : QG.Scalar.Binding.VacancyOrbitFamily m) :=
      extract_isometry_iff c T (retainedShapes F) R
        (retainedShapes_isometry F R (Equiv.refl _)) k
    exact propext (or_congr (rotate vacancyFrameFive.toVacancyOrbitFamily)
      (rotate vacancyFrameSix.toVacancyOrbitFamily)).symm
  constructor
  · intro V hV n a b e k σ _ low
    let f : Fin a ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
    refine propext (retain_comp (c := c) (T := T) f k ?_)
    intro j hj
    cases h : e.symm j with
    | inl z => exact ⟨z, (congrArg e h).symm.trans (e.apply_symm_apply j)⟩
    | inr z =>
      have eq : e (.inr z) = j := (congrArg e h).symm.trans (e.apply_symm_apply j)
      exact (hj.not_ge (hV (eq ▸ low z))).elim
  · intro d n p x low
    let e : Fin n ↪ Fin (d+n) := ⟨Fin.natAdd d, Fin.natAdd_injective n d⟩
    have cover (j : Fin (d+n)) (hj : T < frequency c ((Removal.join p x).1 j)) :
        ∃ z, e z = j := by
      induction j using Fin.addCases with
      | left z => exact ((low z).not_gt (by simpa only [Removal.join, Fin.append_left] using hj)).elim
      | right z => exact ⟨z, rfl⟩
    have rest : (Removal.join p x).1 ∘ e = x.1 := by
      funext j
      exact Fin.append_right _ _ _
    apply propext
    have h := retain_comp e (Removal.join p x).1 cover
    rw [rest] at h
    exact h

end QG.Scalar.Integration.RegisteredShift
