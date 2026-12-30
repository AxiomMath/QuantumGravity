import QG.Scalar.Integration.Shapes.RegisteredShapeBodyMoving
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedLegActions

/-! The moving read and the rotation intertwiner transport the finite
orientation expansion to the physical new leg. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw (opens)
open QG.ScalarModel.Null (Harmonics)
open QG.Canonical.BH.IdleLaw (Feed Opening seed)
open QG.Scalar.Microscopic.PhysicalMountedLegActions (newLeg)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {P : OriginalWalk x H F s}

/-- Move and rotate the signed seed on the given original walk. -/
def newLeg (G : Entry P) (E : OriginalWalk.Exit P) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (g : Mat3) (e : PartnerFrame.Signs) (q : Four)
    (l : Option P.partnerFrame.Index) (j : Fin P.orient) : x.H.E :=
  P.axes.rotate g e (OriginalWalk.moving P E z (q.1 - opens s) l (OriginalWalk.seed G g e j))

variable {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
  {T : Unitary P.transport.K P.transport.K}

/-- The same orientation change acts on the vacant new leg and on each
carried new leg, where the latter also reads the partner matrix. -/
theorem BodyAction.newLeg (act : BodyAction P V M T) (G : Entry P) (E : OriginalWalk.Exit P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (E.Z a))
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs)
    {q q' : Four} (hAge : q.1 = q'.1)
    (rot : ∀ v, P.axes.rotate g e (V v) = U (P.axes.rotate g' e' v))
    (seeds : ∀ j, OriginalWalk.seed G g e j = ∑ k, ⟪ket k, R (ket j)⟫_ℂ • T (OriginalWalk.seed G g' e' k)) :
    (∀ j, OriginalWalk.newLeg G E z g e q none j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • U (OriginalWalk.newLeg G E z g' e' q' none k)) ∧
    ∀ l j, OriginalWalk.newLeg G E z g e q (some l) j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (∑ i, M l i • U (OriginalWalk.newLeg G E z g' e' q' (some i) k)) := by
  constructor
  · intro j
    simp only [OriginalWalk.newLeg, hAge]
    rw [seeds j, moving_sum_smul]
    simp only [act.moving_vacant E hV hT henergy hfree hexit, map_sum, map_smul, rot]
  · intro l j
    simp only [OriginalWalk.newLeg, hAge]
    rw [seeds j, moving_sum_smul]
    simp only [act.moving_carried E hT henergy, map_sum, map_smul, rot]

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}
  {V : Unitary x.H x.H} {M : P.partnerFrame.Index → P.partnerFrame.Index → ℂ}
  {T : Unitary P.transport.K P.transport.K}

theorem BodyAction.newLeg (act : BodyAction P V M T) (G : Feed p P)
    (hV : Function.Commute V P.walk.S) (hT : Function.Commute T P.transport.U)
    (henergy : ∀ t, Function.Commute T (P.transport.energy.bounded (forward 1 t)))
    (hfree : ∀ t, Function.Commute V (x.F.free t))
    (hexit : ∀ a, Function.Commute V (G.E.Z a))
    (U : Unitary x.H x.H) (R : Unitary (Dits P.orient) (Dits P.orient))
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (g g' : Mat3) (e e' : PartnerFrame.Signs)
    {q q' : Four} (hAge : q.1 = q'.1)
    (rot : ∀ v, P.axes.rotate g e (V v) = U (P.axes.rotate g' e' v))
    (seeds : ∀ j, seed G g e j = ∑ k, ⟪ket k, R (ket j)⟫_ℂ • T (seed G g' e' k)) :
    (∀ j, newLeg G z g e q none j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • U (newLeg G z g' e' q' none k)) ∧
    ∀ l j, newLeg G z g e q (some l) j =
      ∑ k, ⟪ket k, R (ket j)⟫_ℂ • (∑ i, M l i • U (newLeg G z g' e' q' (some i) k)) :=
  act.toOriginalWalk.newLeg (OriginalWalk.ofFeed G) (OriginalWalk.ofExit G.E)
    hV hT henergy hfree hexit U R z g g' e e' hAge rot seeds

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
