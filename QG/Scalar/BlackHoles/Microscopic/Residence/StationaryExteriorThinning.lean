import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorColumns

/-! Exact crossing coefficient law at every nonempty legal target. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private spectatorVacuum spectatorVacuum_read from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private partnerSlotIndex partnerSlotColumn_address partnerSlotColumn_orthogonal
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private Label Axis crossingFrame incoming crossingFrame_incoming crossingFrame_action
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}

variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
variable (E : ExteriorFallbackMargins d)
variable (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
variable (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
  ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev Y := walk (x := x) (H := H) G A E decay

/-- The transmission multiplies every legal nonvacuum target against
each vacuum source at a crossing by the exact positive square root. -/
theorem coefficient_crossing_nonempty (source target : PartnerWalk.Address d D)
    (hs : PartnerWalk.legal s source.level source.partner)
    (ht : PartnerWalk.legal s target.level target.partner)
    (hz : source.word.val = 0) (hn : target.word.val ≠ 0)
    (hc : PartnerPorts.crosses s source.level) :
    (transmitted G A B E hmargin decay).coefficients target source =
      (Real.sqrt (P.transmission source.level) : ℂ) *
        (comparison G A B E hmargin decay).coefficients target source := by
  let Y := Y (x := x) (H := H) G A E decay
  let v := spectatorVacuum (x := x) (H := H) G A E decay
  have hnorm : ⟪v,v⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map,
      spectatorVacuum_read (x := x) (H := H) G A E decay, QG.Boson.vacuum_unit]
  obtain ⟨⟨m,j,ν⟩,a⟩ := source
  have hν : ν = PartnerWalk.vacuumWord := Subtype.ext hz
  subst ν
  let i : PartnerLevelRows d D m := (j,⟨a,hs⟩)
  let e : Axis (D := D) G A (F := F) m := incoming G A i
  let u := PartnerWalk.atAddress Y (partnerBody x d D) target v
  let C := transmitted G A B E hmargin decay
  let C₀ := comparison G A B E hmargin decay
  let T := stationaryLabeledContact (Label (D := D) m)
    (stationaryThinnedOrdinaryReduced G A F m (P.transmission m))
  let T₀ := stationaryLabeledContact (Label (D := D) m)
    (stationaryOrdinaryReduced G A F m)
  let α : ℂ := Real.sqrt (P.transmission m)
  have hC : C.map (crossingFrame G A B E decay hc e v) =
      ∑ k, T k e • crossingFrame G A B E decay hc k v := by
    have h := crossingFrame_action G A B E hmargin decay hc (physicalTransmission P)
      (physicalTransmission_bounds P) e v
    simpa only [C, transmitted, T, physicalTransmission, ite_eq_left hc] using h
  have hC₀ : C₀.map (crossingFrame G A B E decay hc e v) =
      ∑ k, T₀ k e • crossingFrame G A B E decay hc k v := by
    have h := crossingFrame_action G A B E hmargin decay hc (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) e v
    simpa only [C₀, comparison, T₀, stationaryThinnedOrdinaryReduced_one] using h
  have hsrc : PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) v =
      crossingFrame G A B E decay hc e v :=
    (partnerSlotColumn_address Y (PartnerWalk.emptyAddress m j a) hs v).trans
      (congrArg (fun Q => Q v) (crossingFrame_incoming G A B E decay hc i)).symm
  have hcoeff := C.matrix target (PartnerWalk.emptyAddress m j a) ht hs v v
  have hcoeff₀ := C₀.matrix target (PartnerWalk.emptyAddress m j a) ht hs v v
  rw [hsrc, hC, hnorm, mul_one, inner_sum] at hcoeff
  rw [hsrc, hC₀, hnorm, mul_one, inner_sum] at hcoeff₀
  change C.coefficients target (PartnerWalk.emptyAddress m j a) =
    α * C₀.coefficients target (PartnerWalk.emptyAddress m j a)
  rw [← hcoeff, ← hcoeff₀, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨k,b⟩ _
  rcases k with k | k
  · have hvac : ⟪u, crossingFrame G A B E decay hc ((.inl k),b) v⟫_ℂ = 0 := by
      change ⟪u, crossingFrame G A B E decay hc (incoming G A (k,b)) v⟫_ℂ = 0
      rw [crossingFrame_incoming]
      change ⟪PartnerWalk.atAddress Y (partnerBody x d D) target v,
        partnerSlotColumn Y (partnerLevelVacuum (k,b)) v⟫_ℂ = 0
      rw [partnerSlotColumn_address Y target ht v]
      exact partnerSlotColumn_orthogonal Y
        (fun h => hn (congrArg (fun p : PartnerSlotIndex d D => p.2.val) h)) v v
    rw [inner_smul_right, inner_smul_right, hvac, mul_zero, mul_zero, mul_zero]
  · have hmat : T (.inr k,b) e = α * T₀ (.inr k,b) e := by
      change stationaryLabeledContact (Label (D := D) m)
          (stationaryThinnedOrdinaryReduced G A F m (P.transmission m)) (Sum.inr k,b) (Sum.inl j,i.2) =
        α * stationaryLabeledContact (Label (D := D) m)
          (stationaryOrdinaryReduced G A F m) (Sum.inr k,b) (Sum.inl j,i.2)
      rw [stationaryLabeledContact_read, stationaryLabeledContact_read,
        stationaryThinnedOrdinaryReduced_outgoing G A F (P.transmissionBounds m hc)]
      split <;> simp [α]
    rw [inner_smul_right, inner_smul_right, hmat, mul_assoc]

end QG.Scalar.Microscopic.StationaryExterior
