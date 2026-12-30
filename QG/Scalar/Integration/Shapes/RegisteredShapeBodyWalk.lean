import QG.Scalar.Integration.Shapes.RegisteredShapeExteriorWalk
import QG.Scalar.Integration.Shapes.RegisteredShapeContact
import QG.Scalar.Integration.Shapes.RegisteredShapePartnerSpectator
import QG.Scalar.Integration.Shapes.RegisteredShapeBodySeed
import QG.Scalar.Integration.Shapes.RegisteredShapeBodyFree
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! Both generators act on the stationary walks with their original
comparison and transmitted contact, before registration. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Live Opening Feed)
open QG.Scalar.Microscopic
open scoped Classical InnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator
open QG.ScalarModel.Null
open QG.ScalarModel.BH.IdleLaw (Mesh dimension spacing threshold Allocation)

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open PhysicalStationaryOpening (Family)
open private rotMatrix inverseRotation from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace OriginalWalk

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "O" => exterior (m := m) (L := L) G M Z E clearance decay
local notation "S" => x.θ.boundary.symmetry.sign

private theorem stationary_walks
    {V : Unitary x.H x.H} {mat : D.Index → D.Index → ℂ}
    {T : Unitary (O).transport.K (O).transport.K}
    (act : BodyAction O V mat T)
    (packet : ∀ i, V ((O).ports.packet 0 i) = ∑ l, mat l i • (O).ports.packet 0 l)
    (coherent : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      (∀ t : ℝ, V (x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • a k)) =
        x.F.expVec (fun k => forward 1 t (IdleLaw.center s (frequency c k)) • b k)) ∧
      ∀ k, frequency c k ∉ PartnerSplit.partnerBand (O).ports → b k = a k)
    (spectator : ∀ v : (O).walk.slot.rem.E,
      (∃ w, V ((O).walk.slot.V PartnerWalk.vacuumWord v) = (O).walk.slot.V PartnerWalk.vacuumWord w) ∧
      (∃ w, V.symm ((O).walk.slot.V PartnerWalk.vacuumWord v) = (O).walk.slot.V PartnerWalk.vacuumWord w))
    (step : Function.Commute V (O).walk.S) :
    Function.Commute T (O).transport.U ∧ Function.Commute T (O).transport.Uphys ∧
      ∀ t, Function.Commute T ((O).transport.energy.bounded (forward 1 t)) := by
  have rows := packet_matrix_rows O mat (packet_matrix_columns O V mat packet)
  have hoff (a : Amp) (ha : Amplitude a) :
      ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
        ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k := by
    obtain ⟨b, hb, he, _, ho⟩ := coherent a ha
    exact ⟨b, hb, he, ho⟩
  have contact := stationaryExterior_contact_commutes (P := P) (M := mat) (T := T)
    act.vacant act.carried hoff packet G M Z E clearance decay rows spectator
  have hC : Function.Commute T (O).transport.physical.map :=
    contact _ (StationaryPartnerDesign.physicalTransmission_bounds P)
  refine ⟨act.visit step (contact (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)), ?_, act.energy ?_⟩
  · intro v
    rw [(O).transport.visitPhys, (O).transport.visitPhys, act.step step _, hC v]
  · intro a ha
    obtain ⟨b, hb, he, phase, _⟩ := coherent a ha
    exact ⟨b, hb, he, phase⟩

private theorem spectator_range :
    Set.range ((O).walk.slot.V PartnerWalk.vacuumWord) =
      (visitSlotSpace x H (O).d (· ≠ 0) : Set x.H.E) :=
  visitSlotSpace_vacuum x H (O).d (O).ports.spacingPositive

/-- The same unitary that transports the signed seed commutes with both
visits and the rounded phase, at the original stationary price. -/
theorem BodyAction.sign_walks
    {T : Unitary (O).transport.K (O).transport.K}
    (act : BodyAction O (partnerOnly O 1 (false, true) S) (signMatrix O) T) :
    Function.Commute T (O).transport.U ∧ Function.Commute T (O).transport.Uphys ∧
      ∀ t, Function.Commute T ((O).transport.energy.bounded (forward 1 t)) :=
  stationary_walks G M Z E clearance decay act (packet_sign O) (partnerOnly_sign_coherent O)
    (partnerOnly_sign_spectator O (spectator_range G M Z E clearance decay)) (partnerOnly_sign_step O)

/-- The full rest rotation, including every transmission and outgoing
label of the chosen opening. -/
theorem BodyAction.rotation_walks (R : Lorentz) (hL : R.L (1,0) = (1,0))
    {T : Unitary (O).transport.K (O).transport.K}
    (act : let g := rotMatrix (QG.Scalar.Binding.vacancyLorentzRotation R hL)
      BodyAction O (partnerOnly O g (false, false) (x.F.boost R)) ((O).partnerFrame.rotation g) T) :
    Function.Commute T (O).transport.U ∧ Function.Commute T (O).transport.Uphys ∧
      ∀ t, Function.Commute T ((O).transport.energy.bounded (forward 1 t)) :=
  stationary_walks G M Z E clearance decay act (packet_rotation O R hL) (partnerOnly_rotation_coherent O R hL)
    (partnerOnly_rotation_spectator O R hL (spectator_range G M Z E clearance decay)) (partnerOnly_rotation_step O R hL)

end OriginalWalk

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
    {F : Barrier} {sys : Canonical.BH.System w f J F} (A : Family sys) (key : Live sys)

local notation "O" => A.table.atKey key
local notation "S" => x.θ.boundary.symmetry.sign

theorem BodyAction.sign_walks
    {T : Unitary (A.table.atKey key).transport.K (A.table.atKey key).transport.K}
    (act : BodyAction O (partnerOnly O 1 (false, true) S) (signMatrix O) T) :
    Function.Commute T (O).transport.U ∧ Function.Commute T (O).transport.Uphys ∧
      ∀ t, Function.Commute T ((O).transport.energy.bounded (forward 1 t)) := by
  let E := A.atKey key
  exact OriginalWalk.BodyAction.sign_walks (m := (O).initial) (L := (O).frame)
    E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay act.toOriginalWalk

theorem BodyAction.rotation_walks (L : Lorentz) (hL : L.L (1,0) = (1,0))
    {T : Unitary (A.table.atKey key).transport.K (A.table.atKey key).transport.K}
    (act : let R := rotMatrix (QG.Scalar.Binding.vacancyLorentzRotation L hL)
      BodyAction O (partnerOnly O R (false, false) (x.F.boost L)) ((O).partnerFrame.rotation R) T) :
    Function.Commute T (O).transport.U ∧ Function.Commute T (O).transport.Uphys ∧
      ∀ t, Function.Commute T ((O).transport.energy.bounded (forward 1 t)) := by
  let E := A.atKey key
  exact OriginalWalk.BodyAction.rotation_walks (m := (O).initial) (L := (O).frame)
    E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay L hL act.toOriginalWalk

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
