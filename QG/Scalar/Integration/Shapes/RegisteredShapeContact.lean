import QG.Scalar.Integration.Shapes.RegisteredShapeContactAxes
import QG.Scalar.Integration.Shapes.RegisteredShapeContactFixed
import QG.Scalar.Integration.Shapes.RegisteredShapeContactBands

/-! The partner action commutes with the whole exterior-completed
contact, including the reverse block and unused states. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Filter
open scoped Topology Matrix.Norms.L2Operator
open private action_on_levelFrame from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts
open private spectatorVacuum spectatorVacuum_read from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
    {V : Unitary x.H x.H} {M : D.Index → D.Index → ℂ}

variable {T : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D)}
    (vacant : ∀ m j v, T (partnerBody x d D m j none v) = partnerBody x d D m j none (V v))
    (carried : ∀ m j i v, T (partnerBody x d D m j (some i) v) =
      ∑ l, M l i • partnerBody x d D m j (some l) (V v))
    (coherent : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k)
    (packet : ∀ i, V (P.packet 0 i) = ∑ l, M l i • P.packet 0 l)

include vacant carried coherent packet in
private theorem contact_commutes
    (rows : ∀ a b, ∑ l, M a l * conj (M b l) = if a = b then 1 else 0)
    (spectator : ∀ v : Y.slot.rem.E,
      (∃ w, V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w) ∧
      (∃ w, V.symm (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w))
    (hs : 0 < spacing s) (v₀ : Y.slot.rem.E) (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
    (L : ∀ m, PartnerLevelGate P g m)
    (labels : ∀ m, LevelLabels (L m))
    (sep : ∀ m j, PartnerWalk.disjointLines P ((L m).output j).edge.word.val) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    Function.Commute T (partnerContactUnitary Y B.toBlocks.toMatrix) := by
  let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
  have level (m : ℕ) := contact_level_action vacant carried coherent packet rows spectator
    hs v₀ hv₀ (L m) (labels m) (sep m) (partnerContactUnitary Y B.toBlocks.toMatrix)
    (action_on_levelFrame Y hs v₀ hv₀ hreal L m)
  exact level_contact_commute Y hs v₀ hv₀ hreal L T (fun m => (level m).1)
    (fun w hw m => (level m).2 w (hw m)) (contact_fixed_of_frame_orthogonal Y B)

variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
    (E : ExteriorFallbackMargins d)
    (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

include vacant carried coherent packet in
/-- All legal transmissions, in particular the comparison and physical
walks, use the same action on the original body. -/
theorem stationaryExterior_contact_commutes
    (rows : ∀ a b, ∑ l, M a l * conj (M b l) = if a = b then 1 else 0)
    (spectator : let Y := StationaryExterior.walk (x := x) (H := H) G A E decay
      ∀ v : Y.slot.rem.E,
        (∃ w, V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w) ∧
        (∃ w, V.symm (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w))
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Icc 0 1) :
    Function.Commute T (StationaryExterior.contact G A B E hmargin decay τ hτ).map := by
  let L := stationaryExteriorPartnerLevels G A B E hmargin τ hτ
  apply contact_commutes vacant carried coherent packet rows spectator G.spacing_pos
    (spectatorVacuum (x := x) (H := H) G A E decay)
    (spectatorVacuum_read (x := x) (H := H) G A E decay) B.realPacket L
    (stationaryExterior_level_labels G A B E hmargin τ hτ)
  intro m j
  obtain ⟨k, hk⟩ := (L m).active j
  exact stationaryExterior_active_disjointLines G A B E hmargin m k ((L m).output j).edge hk

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
