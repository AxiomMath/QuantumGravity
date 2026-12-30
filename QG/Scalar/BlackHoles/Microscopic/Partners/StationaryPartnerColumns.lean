import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerInstallation

/-! The full Hilbert spectator column on the installed partner
contacts, and equality of the two columns away from crossings. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryPartnerDesign

open private ordinaryWalk spectatorVacuum spectatorVacuum_read levels matrix
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerInstallation
open private partnerSlotColumn_address from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
variable (decay : ∀ m > 0,
  Filter.Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖)
    Filter.atTop (nhds 0))

private abbrev Y := ordinaryWalk (x := x) (H := H) G A decay

/-- The finite formula uses the actual slot column and leaves the
whole spectator vector unchanged. -/
theorem vacuum_action (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    (m : ℕ) (L : PartnerLevelGate P (stationaryGates G A F) m)
    (hL : levels G A B τ hτ m = L) (i : PartnerLevelRows d D m)
    (v : (Y (x := x) (H := H) G A decay).slot.rem.E) :
    let _ := L.finite
    (B.contact G A decay τ hτ).map
      (partnerSlotColumn (Y (x := x) (H := H) G A decay) (partnerLevelVacuum i) v) =
      (∑ j : PartnerLevelRows d D m, L.gate (.inl j) (.inl i) •
        partnerSlotColumn (Y (x := x) (H := H) G A decay) (partnerLevelVacuum j) v) +
      ∑ j : L.Out, L.gate (.inr j) (.inl i) •
        PartnerWalk.output (Y (x := x) (H := H) G A decay) P (partnerBody x d D)
          m (L.output j).carried (L.output j).edge v := by
  subst L
  exact partnerLevelContact_vacuum_action (Y (x := x) (H := H) G A decay)
    G.spacing_pos _ (spectatorVacuum_read (x := x) (H := H) G A decay)
    B.realPacket (levels G A B τ hτ) m i v

private theorem levels_other {m : ℕ} (hc : ¬ PartnerPorts.crosses s m) :
    levels G A B (physicalTransmission P) (physicalTransmission_bounds P) m =
      levels G A B (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) m := by
  unfold levels stationaryPartnerLevels
  by_cases ho : main d m ∨ lowRange d m
  · simp only [dite_eq_left ho, physicalTransmission, ite_eq_right hc]
  · simp only [dite_eq_right ho]

theorem vacuum_action_other {m : ℕ} (hc : ¬ PartnerPorts.crosses s m)
    (i : PartnerLevelRows d D m)
    (v : (Y (x := x) (H := H) G A decay).slot.rem.E) :
    (B.transmitted G A decay).map
      (partnerSlotColumn (Y (x := x) (H := H) G A decay) (partnerLevelVacuum i) v) =
    (B.comparison G A decay).map
      (partnerSlotColumn (Y (x := x) (H := H) G A decay) (partnerLevelVacuum i) v) := by
  let L := levels G A B (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) m
  exact (vacuum_action G A B decay _ _ m L (levels_other G A B hc) i v).trans
    (vacuum_action G A B decay _ _ m L rfl i v).symm

/-- For a vacuum source outside the crossing interval, all legal
address coefficients agree, including nonempty target addresses. -/
theorem coefficient_other (source target : PartnerWalk.Address d D)
    (hs : PartnerWalk.legal s source.level source.partner)
    (ht : PartnerWalk.legal s target.level target.partner)
    (hv : source.word.val = 0) (hc : ¬ PartnerPorts.crosses s source.level) :
    (B.transmitted G A decay).coefficients target source =
      (B.comparison G A decay).coefficients target source := by
  let Y := Y (x := x) (H := H) G A decay
  let v := spectatorVacuum (x := x) (H := H) G A decay
  have hnorm : ⟪v,v⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map,
      spectatorVacuum_read (x := x) (H := H) G A decay, QG.Boson.vacuum_unit]
  obtain ⟨⟨m,j,ν⟩,a⟩ := source
  have hν : ν = PartnerWalk.vacuumWord := Subtype.ext hv
  subst ν
  have h := vacuum_action_other G A B decay hc (j,⟨a,hs⟩) v
  have hp := (B.transmitted G A decay).matrix target
    (PartnerWalk.emptyAddress m j a) ht hs v v
  have hb := (B.comparison G A decay).matrix target
    (PartnerWalk.emptyAddress m j a) ht hs v v
  have hsrc : PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) v =
      partnerSlotColumn Y (partnerLevelVacuum (j,⟨a,hs⟩)) v :=
    partnerSlotColumn_address Y (PartnerWalk.emptyAddress m j a) hs v
  rw [hsrc, h, hnorm, mul_one] at hp
  rw [hsrc, hnorm, mul_one] at hb
  exact hp.symm.trans hb

end QG.Scalar.Microscopic.StationaryPartnerDesign
