import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedNativeFront

/-! The ordered entrance and its angular admission on the original physical ports. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.OldSource (Sections)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic (physicalHistoryAxes)
open private projector_intertwine from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedNativeFront

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {m n : ℕ}

/-- The finite ordered embedding, proper rotation and both physical signs. -/
structure OriginalOrder (L : Canonical.BH.IdleLaw.Frames s n (dimension d m))
    {D : PartnerFrame.Data s L.μ} (P : PartnerPorts.Data x H F d D) where
  pre : Iso (Dits n) x.H
  rotation : ∀ g, spinFrame g → ∀ v, (physicalHistoryAxes P).rotation g (pre v) = pre (L.rotate g v)
  parity : Unitary (Dits n) (Dits n)
  parityOn : ∀ v, (physicalHistoryAxes P).parity (pre v) = pre (parity v)
  scalar : Unitary (Dits n) (Dits n)
  scalarOn : ∀ v, x.θ.boundary.symmetry.sign (pre v) = pre (scalar v)

namespace OriginalOrder

variable {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
  {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D} (S : OriginalOrder L P)

/-- The sections use the original ordered embedding and physical rotation. -/
def sections : Sections x L where
  pre := S.pre
  rotate := (physicalHistoryAxes P).rotation
  signed := projector_intertwine S.pre _ S.scalar S.scalarOn
  rotateOn := S.rotation

/-- Rotate the finite orientation, then apply spatial parity and the scalar sign. -/
def signedAction (g : Mat3) (e : PartnerFrame.Signs) : Unitary (Dits n) (Dits n) :=
  let one := LinearIsometryEquiv.refl ℂ (Dits n).E
  ((L.rotate g).trans (if e.1 then S.parity else one)).trans
    (if e.2 then S.scalar else one)

private theorem signedAction_on (g : Mat3) (hg : spinFrame g) (e : PartnerFrame.Signs)
    (v : (Dits n).E) :
    (physicalHistoryAxes P).full g e (S.pre v) = S.pre (S.signedAction g e v) := by
  rcases e with ⟨e₁, e₂⟩
  cases e₁ <;> cases e₂ <;>
    simp [PartnerSplit.Data.full, PartnerSplit.signedAction, signedAction,
      S.rotation g hg, S.parityOn, S.scalarOn]

/-- The original Haar kernel and partner basis give the exact angular admission. -/
def admission : PartnerEntry.Admission (physicalHistoryAxes P) S.sections where
  rotate := S.signedAction
  unsigned g _ := by ext v; rfl
  action := signedAction_on S
  reproduce g h _ hh a b := QG.Scalar.Microscopic.StationaryExterior.physicalPartner_reproduce L D g h hh a b

section StationaryOpening

open QG.Scalar.Microscopic.PhysicalStationaryOpening (Inputs opening)
open QG.Scalar.Microscopic.PhysicalSelectedNativeFront (OrderedSections)

variable {w : Field x} {f : Factors x} {J : ℝ} {B : Canonical.BH.System w f J F}
  {copies : ℕ} (A : QG.Scalar.Microscopic.PhysicalShapeDyads.Family B copies) (q : Fin copies)
  (l : A.Late) (E : Inputs B l.val.val)

/-- Install the same ordered embedding and actions at the selected opening. -/
def toOrderedSections (S : OriginalOrder E.entrance.frames E.ports) :
    OrderedSections (opening A q l E) where
  pre := S.pre
  rotation := S.rotation
  parity := S.parity
  parityOn := S.parityOn
  scalar := S.scalar
  scalarOn := S.scalarOn

variable (T : OriginalOrder E.entrance.frames E.ports)

theorem toOrderedSections_pre : (T.toOrderedSections A q l E).pre = T.pre := rfl

theorem toOrderedSections_signedAction :
    QG.Scalar.Microscopic.PhysicalSelectedNativeFront.signedAction (T.toOrderedSections A q l E) = T.signedAction :=
  rfl

theorem toOrderedSections_admission_rotate :
    (QG.Scalar.Microscopic.PhysicalSelectedNativeFront.admission (T.toOrderedSections A q l E)).rotate =
      T.admission.rotate :=
  rfl

end StationaryOpening

end OriginalOrder

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
