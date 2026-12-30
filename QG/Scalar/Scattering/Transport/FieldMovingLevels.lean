import QG.Scalar.Scattering.Transport.FieldBindingLevels
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels

/-! The physical old and late successor level sums have cut actions. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open MovingVacancyGeometry (oldStrip lateStrip)

open private MovingPhysicalLevels.level_range MovingPhysicalLevels.onBall
  MovingPhysicalLevels.Family.recoil MovingPhysicalLevels.Family.key_injective
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The closed sum of the actual positive-depth levels of either moving chain
has the cut action on every norm-bounded physical sequence. -/
theorem FieldCutAction.of_movingLevels {b : Radius} (p : Body.Calibration b)
    (family : MovingPhysicalLevels.Family) (lower : ℕ → ℝ) {head : ℕ → Op x.H}
    (H : MovingPhysicalLevels.Heads x head)
    (hBank : MovingPhysicalLevels.HeadVacancyOrthogonal p family lower head) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ =>
      (MovingPhysicalLevels.levels p family lower H hBank).level (a.1 + 1) a.2)) := by
  let A := MovingPhysicalLevels.levels p family lower H hBank
  let P (a : ℕ × ℕ) := A.level (a.1 + 1) a.2
  let key (a : ℕ × ℕ) := (family.key a.2 a.1).patch
  let V (a : ℕ × ℕ) := MovingVacancyBanks.bank x (oldStrip p) lateStrip lower (key a)
  change FieldCutAction x (fieldCutLevelSum P)
  have hP (a : ℕ × ℕ) : Body.project (P a) := A.projection (a.1 + 1) a.2
  have ha : Pairwise fun i l => P i * P l = 0 := by
    intro i l hil
    apply @ShiftLevels.apart _ _ A (i.1 + 1, i.2) (l.1 + 1, l.2)
    intro he
    obtain ⟨hd, hj⟩ := Prod.mk.inj he
    exact hil (Prod.ext (Nat.add_right_cancel hd) hj)
  have hV : Pairwise fun i l => (V i).apart (V l) := by
    intro i l hil
    exact @MovingVacancyBanks.apart c x (oldStrip p) lateStrip lower (key i) (key l) (fun he =>
      hil ((Equiv.prodComm ℕ ℕ).injective
        (MovingPhysicalLevels.Family.key_injective family (MovingVacancyCopies.CopyKey.patch_injective he))))
  refine FieldCutAction.of_vacancyLevels (x := x)
    (I := fun a : ℕ × ℕ => (key a).window (oldStrip p) lateStrip lower) P hP ha V hV
    (fun a v => MovingPhysicalLevels.reads p family lower H hBank a.2 a.1 v) ?_
  intro a
  refine FieldCutAction.of_isometry (x := x) (P a) (MovingPhysicalLevels.embed p family H (a.1 + 1) a.2)
    (MovingPhysicalLevels.level_range p family lower H hBank (a.1 + 1) a.2).subset ?_
  exact FieldCutSequence.of_physicalEmbedding
    (MovingVacancyCopies.plans (oldStrip p) lateStrip (family.key a.2 a.1)
      (MovingPhysicalLevels.Family.recoil p family a.2 a.1))
    (MovingPhysicalLevels.onBall H a.2)

end QG.Scalar.Scattering
