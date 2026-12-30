import QG.Scalar.Integration.Shapes.RegisteredShapeBodyWalk
import QG.Scalar.Integration.Shapes.RegisteredShapeJoinedWalk
import QG.Scalar.Integration.Shapes.RegisteredShapeRawJoined
import QG.Scalar.Integration.Shapes.RegisteredShapeJoinRotation

/-! The two old components are arbitrary at this frame and date.
The conjugate old and direct new orientation actions cancel. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic
open scoped Topology Matrix.Norms.L2Operator

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "T" => QG.Scalar.Microscopic.StationaryExterior.data G M Z E clearance decay

local notation "O" => OriginalWalk.exterior (m := m) (L := L) G M Z E clearance decay
local notation "sgn" => x.θ.boundary.symmetry.sign

variable (X : OriginalWalk.Exit (OriginalWalk.exterior (m := m) (L := L) (d := d) (x := x)
    (H := H) (F := F) (D := D) (P := P) G M Z E clearance decay))

open private rotMatrix inverseRotation from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private recoilTurn from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private physicalCombine_rotation from QG.Scalar.Integration.Shapes.RegisteredShapeJoinRotation
open QG.Scalar.Microscopic.PhysicalMountedLegActions (openingCombine_sign)

local notation "joined" => rawJoined A T X.Z

namespace OriginalWalk

/-- The two signed frames act on the same installed packet at every
date. The vacant term sees only the field sign. -/
theorem joined_sign (g : Mat3) (hg : spinFrame g) (a : Signs) (z : Slot) (q : Four)
    (u v : Fin n → x.H.E)
    (ho : ∀ j, x.F.free (c.length * q.1) (v j) =
      ∑ i, conj ⟪ket i, (A.rotate 1 (false,true)).symm (ket j)⟫_ℂ •
        sgn (x.F.free (c.length * q.1) (u i))) :
    joined g a z none q.1 v = sgn (joined g (a.1,!a.2) z none q.1 u) ∧
      ∀ l : D.Index, joined g a z (some l) q.1 v =
        PartnerFrame.character l.2 (false,true) • sgn (joined g (a.1,!a.2) z (some l) q.1 u) := by
  let Y : Entry O := ⟨S, A⟩
  obtain ⟨U, act, seeds⟩ := exists_sign_seed Y
  obtain ⟨visit, _, energy⟩ := act.sign_walks (m := m) (L := L) G M Z E clearance decay
  have change := act.joined Y X (partnerOnly_sign_step O) visit energy
    (partnerOnly_sign_free O) (partnerOnly_sign_exit X)
    sgn (A.rotate 1 (false,true)).symm z g g a (a.1,!a.2)
    (fun j => x.F.free (c.length * q.1) (v j)) (fun j => x.F.free (c.length * q.1) (u j))
    (q := q) (q' := q) rfl (partnerOnly_sign_rotate O hg a)
    (seeds g hg a) (openingCombine_sign H _) ho
  refine ⟨change.1, fun l => ?_⟩
  have carried := change.2 l
  simp only [signMatrix, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at carried
  exact carried

/-- Rest rotation acts on both legs, including all carried labels.
The date is fixed and the frame and centre use the inverse rotation. -/
theorem joined_rotation (R : Lorentz) (hR : R.L (1,0) = (1,0))
    (g : Mat3) (hg : spinFrame g) (a : Signs) (z : Slot) (q : Four) (u v : Fin n → x.H.E)
    (ho : ∀ j, x.F.free (c.length * q.1) (v j) =
      ∑ i, conj ⟪ket i, (A.rotate (rotMatrix (QG.Scalar.Binding.vacancyLorentzRotation R hR))
        (false,false)).symm (ket j)⟫_ℂ • x.F.boost R (x.F.free (c.length * q.1) (u i))) :
    let r := QG.Scalar.Binding.vacancyLorentzRotation R hR
    let g' := rotMatrix (inverseRotation r) * g
    joined g a z none q.1 v = x.F.boost R (joined g' a z none q.1 u) ∧
      ∀ l : D.Index, joined g a z (some l) q.1 v =
        ∑ i, D.rotation (rotMatrix r) l i • x.F.boost R (joined g' a z (some i) q.1 u) := by
  let Y : Entry O := ⟨S, A⟩
  obtain ⟨U, act, seeds⟩ := exists_rotation_seed Y R hR
  obtain ⟨visit, _, energy⟩ := act.rotation_walks (m := m) (L := L) G M Z E clearance decay R hR
  let r := QG.Scalar.Binding.vacancyLorentzRotation R hR
  exact act.joined Y X (partnerOnly_rotation_step O R hR) visit energy
    (partnerOnly_rotation_free O R hR) (partnerOnly_rotation_exit X R hR)
    (x.F.boost R) (A.rotate (rotMatrix r) (false,false)).symm z g
    (rotMatrix (inverseRotation r) * g) a a (fun j => x.F.free (c.length * q.1) (v j))
    (fun j => x.F.free (c.length * q.1) (u j))
    (q := q) (q' := recoilTurn (inverseRotation r).val q) rfl (partnerOnly_rotation_rotate O hg a R hR)
    (seeds g hg a) (physicalCombine_rotation x H s _ _ _ R hR _) ho

end OriginalWalk

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
