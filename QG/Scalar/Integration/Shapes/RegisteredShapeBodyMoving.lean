import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitCoherentBudget
import QG.Scalar.Integration.Shapes.RegisteredShapeBodyFree
import QG.Scalar.Integration.Shapes.RegisteredShapeWalkTurns

/-! The registered body action passes through the resident and departed
parts of the actual real-age walk. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (dimension lastTurn period)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Opening Exit moving)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {P : OriginalWalk x H F s}
  {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
  {T : Unitary P.transport.K P.transport.K}

namespace BodyAction

variable (act : BodyAction P V M T)
include act

private theorem ongoing_equivariant
    (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (t : ℝ) (i : Fin 2) (v : P.transport.K.E) :
    P.transport.ongoing P.turn t i (T v) = T (P.transport.ongoing P.turn t i v) := by
  unfold PartnerWalk.Data.ongoing
  rw [← turnComponent_commutes P T hT t i v, ← henergy t _, ← act.occupied _]

private theorem lastSector_equivariant
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (t : ℝ) (i : Fin 3) (v : P.transport.K.E) :
    P.transport.lastSector P.turn t i (T v) = V (P.transport.lastSector P.turn t i v) := by
  simp only [PartnerWalk.Data.lastSector, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← turnComponent_commutes P T hT t j v, act.extract, ← lastTurn_commutes P V hV t i j _]

/-- The vacant read carries the field unitary on both resident and departed slots. -/
theorem moving_vacant (E : OriginalWalk.Exit P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (E.Z a))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (v : P.transport.K.E) :
    OriginalWalk.moving P E z t none (T v) = V (OriginalWalk.moving P E z t none v) := by
  cases z with
  | resident i m k =>
      by_cases h : 0 < m ∧ k < dimension P.d m
      · simp only [OriginalWalk.moving, dite_eq_left h]
        rw [act.ongoing_equivariant hT henergy, act.readVacant]
      · simp only [OriginalWalk.moving, dite_eq_right h, map_zero]
  | departed i a =>
      simp only [OriginalWalk.moving, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [act.lastSector_equivariant hV hT, ← hexit a _, ← hfree (c.length * t) _]

/-- The carried read uses the same partner matrix at every age. Departed
slots have no carried component. -/
theorem moving_carried (E : OriginalWalk.Exit P) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (l : P.partnerFrame.Index) (v : P.transport.K.E) :
    OriginalWalk.moving P E z t (some l) (T v) = ∑ i, M l i • V (OriginalWalk.moving P E z t (some i) v) := by
  cases z with
  | resident i m k =>
      by_cases h : 0 < m ∧ k < dimension P.d m
      · simp only [OriginalWalk.moving, dite_eq_left h]
        rw [act.ongoing_equivariant hT henergy, act.readCarried]
      · simp only [OriginalWalk.moving, dite_eq_right h, map_zero, smul_zero, Finset.sum_const_zero]
  | departed i a =>
      simp only [OriginalWalk.moving, Option.isSome_some, ite_true, map_zero, smul_zero, Finset.sum_const_zero]

end BodyAction

private def movingMap (P : OriginalWalk x H F s) (E : OriginalWalk.Exit P) (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ)
    (a : Option P.partnerFrame.Index) : Between P.transport.K x.H :=
  match z with
  | .resident i m k =>
      if h : 0 < m ∧ k < dimension P.d m then
        (P.transport.body m ⟨k, h.2⟩ a).adjoint.comp <|
          (1 - projector P.transport.empty).comp <|
            (P.transport.energy.bounded (forward 1 t)).comp (P.transport.turnComponent P.turn t i)
      else 0
  | .departed i outcome =>
      if a.isSome then 0
      else (x.F.free (c.length * t)).comp <|
        (E.Z outcome).comp (∑ j : Fin 2,
          (P.walk.emitted.bounded (fun u => lastTurn P.turn (t / period P.d) u i j)).comp
            (P.transport.empty.toContinuousLinearMap.adjoint.comp (P.transport.turnComponent P.turn t j)))

private theorem movingMap_apply (P : OriginalWalk x H F s) (E : OriginalWalk.Exit P) (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ)
    (a : Option P.partnerFrame.Index) (v : P.transport.K.E) :
    movingMap P E z t a v = OriginalWalk.moving P E z t a v := by
  cases z with
  | resident i m k =>
      by_cases h : 0 < m ∧ k < dimension P.d m
      · simp only [movingMap, OriginalWalk.moving, dite_eq_left h, ContinuousLinearMap.comp_apply,
          PartnerWalk.Data.ongoing]
      · simp only [movingMap, OriginalWalk.moving, dite_eq_right h, zero_apply]
  | departed i outcome =>
      cases a with
      | none =>
          simp only [movingMap, OriginalWalk.moving, Option.isSome_none, Bool.false_eq_true, ite_false,
            ContinuousLinearMap.comp_apply, sum_apply,
            PartnerWalk.Data.lastSector]
      | some i =>
          simp only [movingMap, OriginalWalk.moving, Option.isSome_some, ite_true, zero_apply]

/-- The actual moving read distributes through a finite coherent superposition
on every slot and partner label. -/
theorem moving_sum_smul {ι : Type*} [Fintype ι] (P : OriginalWalk x H F s) (E : OriginalWalk.Exit P)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (a : Option P.partnerFrame.Index)
    (zetas : ι → ℂ) (u : ι → P.transport.K.E) :
    OriginalWalk.moving P E z t a (∑ k, zetas k • u k) = ∑ k, zetas k • OriginalWalk.moving P E z t a (u k) := by
  simp only [← movingMap_apply, map_sum, map_smul]

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
  {T : Unitary P.transport.K P.transport.K}

namespace BodyAction

variable (act : BodyAction P V M T)
include act

theorem moving_vacant (E : Exit P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (E.Z a))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (v : P.transport.K.E) :
    moving P E z t none (T v) = V (moving P E z t none v) :=
  act.toOriginalWalk.moving_vacant (OriginalWalk.ofExit E) hV hT henergy hfree hexit z t v

theorem moving_carried (E : Exit P) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (l : P.partnerFrame.Index) (v : P.transport.K.E) :
    moving P E z t (some l) (T v) = ∑ i, M l i • V (moving P E z t (some i) v) :=
  act.toOriginalWalk.moving_carried (OriginalWalk.ofExit E) hT henergy z t l v

end BodyAction

theorem moving_sum_smul {ι : Type*} [Fintype ι] (P : Opening B s) (E : Exit P)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (a : Option P.partnerFrame.Index)
    (zetas : ι → ℂ) (u : ι → P.transport.K.E) :
    moving P E z t a (∑ k, zetas k • u k) = ∑ k, zetas k • moving P E z t a (u k) :=
  OriginalWalk.moving_sum_smul (OriginalWalk.ofOpening P) (OriginalWalk.ofExit E) z t a zetas u

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
