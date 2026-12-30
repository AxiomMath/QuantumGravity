import QG.Scalar.Integration.Shapes.RegisteredShapeNewLeg
import QG.Scalar.Integration.Shapes.RegisteredShapeMixLegs

/-! Cancellation at a fixed frame and recoil point. The two legs use
the same transported seed, with the scalar or the rest rotation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (opens)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Feed Opening seed travelling)
open QG.Scalar.Microscopic.PhysicalMountedLegActions (oldLeg JoinAction CombineAction)
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

variable {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
  {T : Unitary P.transport.K P.transport.K}

/-- Recoil and frame pullback on the actual moving slot. -/
theorem BodyAction.joined (act : BodyAction P V M T) (G : Entry P) (E : OriginalWalk.Exit P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (E.Z a))
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs)
    (v v' : Fin P.orient → x.H.E) {q q' : Four} (hAge : q.1 = q'.1)
    (rot : ∀ v, P.axes.rotate g e (V v) = U (P.axes.rotate g' e' v))
    (seeds : ∀ j, OriginalWalk.seed G g e j = ∑ k, ⟪ket k, R (ket j)⟫_ℂ • T (OriginalWalk.seed G g' e' k))
    (join : CombineAction P.join U (q.1 - opens s))
    (old : ∀ j, v j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (v' i)) :
    OriginalWalk.travelling G E v g e z none q = U (OriginalWalk.travelling G E v' g' e' z none q') ∧
    ∀ l, OriginalWalk.travelling G E v g e z (some l) q =
      ∑ i, M l i • U (OriginalWalk.travelling G E v' g' e' z (some i) q') := by
  obtain ⟨empty, carried⟩ := act.newLeg G E hV hT henergy hfree hexit U R z g g' e e' hAge rot seeds
  refine ⟨?_, fun l => travelling_of_mixed_legs G E U R hAge join z g g' e e' v v'
    (some l) some (M l) old (carried l)⟩
  simpa only [one_smul] using travelling_of_mixed_single_leg G E U R hAge join z g g' e e'
    v v' none none 1 old (by simpa only [one_smul] using empty)

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {sys : Canonical.BH.System w f J F} {s : IdleLaw.Setting}
    {P : Opening sys s} {b : Radius} {p : Body.Calibration b}
    {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
    {T : Unitary P.transport.K P.transport.K}

theorem BodyAction.joined (act : BodyAction P V M T) (G : Feed p P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (G.E.Z a))
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs)
    (v : x.H.E) {q q' : Four} (hAge : q.1 = q'.1)
    (rot : ∀ v, P.axes.rotate g e (V v) = U (P.axes.rotate g' e' v))
    (seeds : ∀ j, seed G g e j = ∑ k, ⟪ket k, R (ket j)⟫_ℂ • T (seed G g' e' k))
    (join : JoinAction (P := P) U (q.1 - opens s))
    (old : ∀ j, oldLeg G (U v) q j =
      ∑ i, conj ⟪ket i, R (ket j)⟫_ℂ • U (oldLeg G v q' i)) :
    travelling G (U v) g e z none q = U (travelling G v g' e' z none q') ∧
    ∀ l, travelling G (U v) g e z (some l) q =
      ∑ i, M l i • U (travelling G v g' e' z (some i) q') :=
  act.toOriginalWalk.joined (OriginalWalk.ofFeed G) (OriginalWalk.ofExit G.E)
    hV hT henergy hfree hexit U R z g g' e e' (oldLeg G (U v) q) (oldLeg G v q')
    hAge rot seeds join old

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
