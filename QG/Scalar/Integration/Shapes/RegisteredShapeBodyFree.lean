import QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum

/-! The stationary body action preserves extraction, the free shift
and the rounded joint phase on the full transport space. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Recognition
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Opening)
open QG.Scalar.Microscopic
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private bodyColumn_total from QG.Scalar.Integration.Shapes.RegisteredShapeBodyAction

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {P : OriginalWalk x H F s}
    {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    {T : Unitary P.transport.K P.transport.K} (act : BodyAction P V M T)

namespace BodyAction

include act

theorem extract (v : P.transport.K.E) :
    P.transport.empty.toContinuousLinearMap.adjoint (T v) =
      V (P.transport.empty.toContinuousLinearMap.adjoint v) := by
  let j : Fin (IdleLaw.dimension P.d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  rw [← P.transport.ground j]
  exact act.readVacant 0 j v

theorem occupied :
    Function.Commute T (1 - projector P.transport.empty : Op P.transport.K) := by
  let j : Fin (IdleLaw.dimension P.d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  intro v
  simp only [sub_apply, one_apply_eq_self, map_sub,
    projector, ContinuousLinearMap.comp_apply, ← P.transport.ground j, act.vacant, act.readVacant]

theorem step (hV : Function.Commute V P.walk.S) :
    Function.Commute T P.transport.Sfull := by
  have he : (unitaryOp T).comp (unitaryOp P.transport.Sfull) =
      (unitaryOp P.transport.Sfull).comp (unitaryOp T) := by
    apply onTotal (bodyColumn_total P)
    rintro ⟨m, j, a, v⟩
    change T (P.transport.Sfull (P.transport.body m j a v)) =
      P.transport.Sfull (T (P.transport.body m j a v))
    cases a <;> simp only [P.transport.free, act.vacant, act.carried, hV v, map_sum, map_smul]
  exact DFunLike.congr_fun he

/-- The comparison walk uses the same free shift after the contact. -/
theorem visit (hV : Function.Commute V P.walk.S)
    (hC : Function.Commute T P.transport.comparison.map) :
    Function.Commute T P.transport.U := by
  intro v
  rw [P.transport.visit, P.transport.visit, act.step hV _, hC v]

/-- The rounded grid phase includes the stored partner price on exactly
the levels where the packet index is legal. -/
theorem energy
    (phase : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • a k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • b k))
    (t : ℝ) : Function.Commute T (P.transport.energy.bounded (forward 1 t)) := by
  let E := P.transport.energy.bounded (forward 1 t)
  have he : (unitaryOp T).comp E = E.comp (unitaryOp T) := by
    apply onTotal (bodyColumn_total P)
    rintro ⟨m, j, a, v⟩
    let Y := P.transport.body m j a
    have hh : ((unitaryOp T).comp E).comp Y = (E.comp (unitaryOp T)).comp Y := by
      apply ContinuousLinearMap.ext_on x.F.total
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨h, hh, hv, hp⟩ := phase g hg
      change T (E (P.transport.body m j a (x.F.expVec g))) =
        E (T (P.transport.body m j a (x.F.expVec g)))
      cases a <;> simp only [E, P.transport.grid _ _ _ g hg, map_smul, act.vacant, act.carried,
        hv, hp t, map_sum, P.transport.grid _ _ _ h hh, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    exact DFunLike.congr_fun hh v
  exact DFunLike.congr_fun he

end BodyAction

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    {P : Opening B s} {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    {T : Unitary P.transport.K P.transport.K} (act : BodyAction P V M T)

namespace BodyAction

include act

theorem extract (v : P.transport.K.E) :
    P.transport.empty.toContinuousLinearMap.adjoint (T v) =
      V (P.transport.empty.toContinuousLinearMap.adjoint v) :=
  act.toOriginalWalk.extract v

theorem occupied :
    Function.Commute T (1 - projector P.transport.empty : Op P.transport.K) :=
  act.toOriginalWalk.occupied

theorem step (hV : Function.Commute V P.walk.S) :
    Function.Commute T P.transport.Sfull :=
  act.toOriginalWalk.step hV

theorem visit (hV : Function.Commute V P.walk.S)
    (hC : Function.Commute T P.transport.comparison.map) :
    Function.Commute T P.transport.U :=
  act.toOriginalWalk.visit hV hC

theorem energy
    (phase : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • a k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • b k))
    (t : ℝ) : Function.Commute T (P.transport.energy.bounded (forward 1 t)) :=
  act.toOriginalWalk.energy phase t

end BodyAction

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
