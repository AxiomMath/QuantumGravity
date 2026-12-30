import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerContact
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerSeparation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerReturnDecay

/-! The comparison and transmitted stationary contacts on the same
augmented field, with the two exact vacuum matrix reads. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 1000000

open private ordinary_pos boundary_pos dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private ordinaryResidual_bounds from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates
open private groundVac from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation
open private partnerGroundIndex from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D)
variable (G : StationaryContactData d) (A : Allocation d)

/-- Finite margins used to install both stationary contacts on the
same real angular packet and physical stationary ports. -/
structure StationaryPartnerDesign (P : PartnerPorts.Data x H F d D) : Prop where
  lengthPositive : 0 < length₂ s
  ordinaryPorts : StationaryPortMargins d
  partnerLower : PartnerCode.cutoff s < PartnerPorts.bandScale s / P.C
  partnerUpper : P.C * PartnerPorts.bandScale s + spacing s / 2 ≤ threshold s
  crossingLow : d.C * Real.sqrt (length₂ s) ≤ threshold s
  crossingHigh : (10/9 : ℝ) * threshold s ≤ 2 * s.2.1
  realPacket : ∀ i w, conj (P.angle i w) = P.angle i w

namespace StationaryPartnerDesign

variable {P} (B : StationaryPartnerDesign P)
variable (decay : ∀ m > 0,
  Tendsto (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev ordinaryWalk := physicalWalk x H d G.spacing_pos (stationaryGates G A F) decay

private def spectatorVacuum : (ordinaryWalk (x := x) (H := H) G A decay).slot.rem.E :=
  (physicalWalk_vacuum_slot (x := x) (H := H) G.spacing_pos decay).choose

private theorem spectatorVacuum_read :
    (ordinaryWalk (x := x) (H := H) G A decay).slot.V PartnerWalk.vacuumWord (spectatorVacuum (x := x) (H := H) G A decay) = x.F.o :=
  (physicalWalk_vacuum_slot (x := x) (H := H) G.spacing_pos decay).choose_spec

private def levels (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :=
  stationaryPartnerLevels P G A (stationaryPartnerCrossing_disjoint P G A B.lengthPositive
    B.ordinaryPorts B.partnerLower B.partnerUpper) τ hτ

private def matrix (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) : PartnerContactMatrix d D :=
  (partnerLevelContactFrames (ordinaryWalk (x := x) (H := H) G A decay) G.spacing_pos (spectatorVacuum (x := x) (H := H) G A decay)
    (spectatorVacuum_read (x := x) (H := H) G A decay) B.realPacket (B.levels G A τ hτ)).toBlocks.toMatrix

/-- Install the finite stationary gates at the exact physical prices.
The spectrum and all slot spectators coincide for all transmissions. -/
def contact (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    PartnerWalk.Contact (ordinaryWalk (x := x) (H := H) G A decay) (partnerBody x d D) (partnerGridEnergy x d D) :=
  physicalPartnerContact G.spacing_pos decay (B.matrix G A decay τ hτ)

/-- The common physical trigger on the crossing interval, with unit
transmission used at all other levels. -/
def physicalTransmission (P : PartnerPorts.Data x H F d D) (m : ℕ) : ℝ :=
  if PartnerPorts.crosses s m then P.transmission m else 1

theorem physicalTransmission_bounds (P : PartnerPorts.Data x H F d D) (m : ℕ) :
    physicalTransmission P m ∈ Set.Icc 0 1 := by
  unfold physicalTransmission
  split
  · exact P.transmissionBounds m ‹_›
  · exact ⟨zero_le_one,le_rfl⟩

def comparison := B.contact G A decay (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

def transmitted := B.contact G A decay (physicalTransmission P) (physicalTransmission_bounds P)

include B decay in
theorem vacuum_read (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    (m : ℕ) (i j : PartnerLevelRows d D m) :
    (B.contact G A decay τ hτ).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      (B.levels G A τ hτ m).gate (.inl i) (.inl j) :=
  partnerLevelContact_vacuum_read (ordinaryWalk (x := x) (H := H) G A decay) G.spacing_pos _
    (spectatorVacuum_read (x := x) (H := H) G A decay) B.realPacket (B.levels G A τ hτ) m i j

include B decay in
theorem vacuum_crossing (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    {m : ℕ} (hm : PartnerPorts.crosses s m) (i j : PartnerLevelRows d D m) :
    (B.contact G A decay τ hτ).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then (stationaryPartnerReturn G A F).entry m (τ m) i.1 j.1 else 0 := by
  rw [B.vacuum_read G A decay τ hτ m i j]
  have ho := partnerCrosses_ordinary B.crossingLow B.crossingHigh hm
  unfold levels
  rw [stationaryPartnerLevels_ordinary P G A _ τ hτ ho,
    stationaryPartnerOrdinaryLevel_vacuum P G A _ ho (hτ m)]
  simp only [Subtype.ext_iff]

theorem comparison_vacuum_crossing {m : ℕ} (hm : PartnerPorts.crosses s m)
    (i j : PartnerLevelRows d D m) :
    (B.comparison G A decay).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then (stationaryPartnerReturn G A F).entry m 1 i.1 j.1 else 0 :=
  B.vacuum_crossing G A decay _ _ hm i j

theorem transmitted_vacuum_crossing {m : ℕ} (hm : PartnerPorts.crosses s m)
    (i j : PartnerLevelRows d D m) :
    (B.transmitted G A decay).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then
        (stationaryPartnerReturn G A F).entry m (P.transmission m) i.1 j.1 else 0 := by
  unfold transmitted
  simpa only [physicalTransmission, ite_eq_left hm] using
    B.vacuum_crossing G A decay (physicalTransmission P) (physicalTransmission_bounds P) hm i j

/-- Away from a transmitted crossing, the return matrix is the
ordinary stationary vacuum block replicated on the legal labels. -/
theorem vacuum_unthinned (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    {m : ℕ} (hm : 0 < m) (ht : τ m = 1) (i j : PartnerLevelRows d D m) :
    (B.contact G A decay τ hτ).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then visitVacuumMatrix d (stationaryGates G A F) m i.1 j.1 else 0 := by
  rw [B.vacuum_read G A decay τ hτ m i j]
  by_cases ho : main d m ∨ lowRange d m
  · unfold levels
    rw [stationaryPartnerLevels_ordinary P G A _ τ hτ ho,
      stationaryPartnerOrdinaryLevel_vacuum P G A _ ho (hτ m), ht]
    change (if i.2 = j.2 then (stationaryPartnerReturn G A F).entry m 1 i.1 j.1 else 0) =
      if i.2.val = j.2.val then (stationaryGates G A F).C (m,i.1.val,0) (m,j.1.val,0) else 0
    simp only [Subtype.ext_iff, stationaryOrdinary_return G A F ho]
  · by_cases hb : boundary d m
    · unfold levels
      rw [stationaryPartnerLevels, dite_eq_right ho, dite_eq_left hb]
      unfold stationaryPartnerTerminalLevel
      rw [partnerGateOfAddress_vacuum, visitVacuumMatrix,
        ← stationaryTerminalLabel_vacuum G hb i.1, ← stationaryTerminalLabel_vacuum G hb j.1,
        stationaryTerminal_read G A F hb]
      simp only [Subtype.ext_iff]
    · unfold levels
      rw [stationaryPartnerLevels, dite_eq_right ho, dite_eq_right hb, dite_eq_left hm]
      change stationaryLabeledContact _ (stationaryFallbackContact G F m)
        (.inl i.1,i.2) (.inl j.1,j.2) = _
      rw [stationaryLabeledContact_read, visitVacuumMatrix,
        ← stationaryFallbackLabel_vacuum hm i.1, ← stationaryFallbackLabel_vacuum hm j.1,
        stationaryFallback_read G A F hm ho hb]
      simp only [Subtype.ext_iff]

theorem comparison_vacuum {m : ℕ} (hm : 0 < m) (i j : PartnerLevelRows d D m) :
    (B.comparison G A decay).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then visitVacuumMatrix d (stationaryGates G A F) m i.1 j.1 else 0 :=
  B.vacuum_unthinned G A decay _ _ hm rfl i j

theorem transmitted_vacuum_other {m : ℕ} (hm : 0 < m) (hc : ¬ PartnerPorts.crosses s m)
    (i j : PartnerLevelRows d D m) :
    (B.transmitted G A decay).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then visitVacuumMatrix d (stationaryGates G A F) m i.1 j.1 else 0 :=
  B.vacuum_unthinned G A decay _ _ hm (ite_eq_right hc) i j

theorem vacuum_ground (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    (B.contact G A decay τ hτ).coefficients (partnerSlotAddress (groundVac d D))
      (partnerSlotAddress (groundVac d D)) = 1 := by
  let i : PartnerLevelRows d D 0 := (partnerGroundIndex d D).2
  change (B.contact G A decay τ hτ).coefficients (PartnerWalk.emptyAddress 0 i.1 i.2.val)
    (PartnerWalk.emptyAddress 0 i.1 i.2.val) = 1
  rw [B.vacuum_read G A decay τ hτ 0 i i]
  have ho : ¬ (main d 0 ∨ lowRange d 0) := fun h => (ordinary_pos G h).false
  have hb : ¬ boundary d 0 := fun h => (boundary_pos G h).false
  unfold levels
  rw [stationaryPartnerLevels, dite_eq_right ho, dite_eq_right hb, dite_eq_right (Nat.lt_irrefl 0)]
  exact Matrix.one_apply_eq _

private def propagation (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    PartnerExitPropagation x d D H (B.contact G A decay τ hτ).map :=
  partnerExitPropagation x H d G.spacing_pos (stationaryGates G A F) decay D
    (B.matrix G A decay τ hτ) (B.vacuum_ground G A decay τ hτ)

theorem comparison_decay (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ‖(B.propagation G A decay (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩)).matrix m ^ n‖) atTop (𝓝 0) :=
  partnerVacuumReturn_ordinary_decay d (stationaryGates G A F) decay D (B.matrix G A decay _ _) hm
    (B.comparison_vacuum G A decay hm)

theorem transmitted_decay (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ‖(B.propagation G A decay (physicalTransmission P)
      (physicalTransmission_bounds P)).matrix m ^ n‖) atTop (𝓝 0) := by
  by_cases hc : PartnerPorts.crosses s m
  · let R := stationaryPartnerReturn G A F
    let M : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ :=
      Matrix.of (R.entry m (P.transmission m))
    have hmatrix : (B.propagation G A decay (physicalTransmission P)
        (physicalTransmission_bounds P)).matrix m = partnerLabelReturn d D m M :=
      partnerVacuumReturn_of_label_read d D
        (B.matrix G A decay (physicalTransmission P) (physicalTransmission_bounds P)) m M
        (B.transmitted_vacuum_crossing G A decay hc)
    rw [hmatrix]
    apply partnerLabelReturn_power_decay d D m M
    have hM : M = contactZeroBlock
        (fun i => partnerResidual (ordinaryVacuumResidual A F m i) (P.transmission m)) (G.mix m) := by
      ext i j
      exact stationaryPartnerReturn_entry G A F m _ i j
    rw [hM]
    let : Nonempty (Fin (dimension d m)) := ⟨⟨0,dimension_pos d m⟩⟩
    have ho := partnerCrosses_ordinary B.crossingLow B.crossingHigh hc
    exact partnerReturn_power_decay_of_unthinned _ _ (G.unitary m)
      (ordinaryResidual_bounds A F m)
      ⟨partnerExit_transmission_pos x d D P hc, (P.transmissionBounds m hc).2⟩
      (by simpa only [show visitVacuumMatrix d (stationaryGates G A F) m =
          stationaryVacuum (stationaryGates G A F) m from rfl,
        stationaryOrdinary_vacuum G A F ho] using decay m hm)
  · exact partnerVacuumReturn_ordinary_decay d (stationaryGates G A F) decay D
      (B.matrix G A decay (physicalTransmission P) (physicalTransmission_bounds P)) hm
      (B.transmitted_vacuum_other G A decay hm hc)

/-- Both strong exits on the same augmented body and physical free
shift. All positive levels inherit decay from the ordinary walk. -/
theorem both_exits :
    ∃ out outPhys : Unitary (partnerBodyHilbert x d D) x.H,
      let Y := ordinaryWalk (x := x) (H := H) G A decay
      (∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          (((B.comparison G A decay).map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop
            (𝓝 (out v))) ∧
      ∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          (((B.transmitted G A decay).map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop
            (𝓝 (outPhys v)) :=
  partnerBothExits x d D (ordinaryWalk (x := x) (H := H) G A decay) G.spacing_pos
    (B.comparison G A decay) (B.transmitted G A decay)
    (B.propagation G A decay _ _) (B.propagation G A decay _ _)
    (B.comparison_decay G A decay) (B.transmitted_decay G A decay)

end StationaryPartnerDesign

end QG.Scalar.Microscopic
