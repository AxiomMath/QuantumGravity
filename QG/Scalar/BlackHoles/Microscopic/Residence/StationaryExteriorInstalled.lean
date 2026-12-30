import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPartner

/-! Both strong exits with the exterior replacement installed in the
same ordinary walk and the same augmented physical slots. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private exterior_sizes exteriorFinite ExteriorFinite.M
  actualExterior_read from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride
open private levels from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerInstallation
open private ordinary_pos boundary_pos dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private ordinaryResidual_bounds from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates
open private groundVac from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation
open private partnerGroundIndex from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}

namespace StationaryExterior

set_option maxHeartbeats 1500000

open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
variable (E : ExteriorFallbackMargins d)
variable (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
variable (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
  ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev gates := stationaryGatesWithExterior (F := F) G A E

def walk : Walk x H (gates (F := F) G A E) :=
  physicalWalk x H d G.spacing_pos (gates G A E) (stationaryGatesWithExterior_decay G A E decay)

private def spectatorVacuum : (walk (x := x) (H := H) G A E decay).slot.rem.E :=
  (physicalWalk_vacuum_slot (x := x) (H := H) G.spacing_pos
    (stationaryGatesWithExterior_decay G A E decay)).choose

private theorem spectatorVacuum_read :
    (walk (x := x) (H := H) G A E decay).slot.V PartnerWalk.vacuumWord
      (spectatorVacuum (x := x) (H := H) G A E decay) = x.F.o :=
  (physicalWalk_vacuum_slot (x := x) (H := H) G.spacing_pos
    (stationaryGatesWithExterior_decay G A E decay)).choose_spec

private def matrix (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) : PartnerContactMatrix d D :=
  (partnerLevelContactFrames (walk (x := x) (H := H) G A E decay) G.spacing_pos
    (spectatorVacuum (x := x) (H := H) G A E decay)
    (spectatorVacuum_read (x := x) (H := H) G A E decay)
    B.realPacket (stationaryExteriorPartnerLevels G A B E hmargin τ hτ)).toBlocks.toMatrix

def contact (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    PartnerWalk.Contact (walk (x := x) (H := H) G A E decay) (partnerBody x d D)
      (partnerGridEnergy x d D) :=
  physicalPartnerContact G.spacing_pos (stationaryGatesWithExterior_decay G A E decay)
    (matrix G A B E hmargin decay τ hτ)

theorem vacuum_read (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    (m : ℕ) (i j : PartnerLevelRows d D m) :
    (contact G A B E hmargin decay τ hτ).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      (stationaryExteriorPartnerLevels G A B E hmargin τ hτ m).gate (.inl i) (.inl j) :=
  partnerLevelContact_vacuum_read (walk (x := x) (H := H) G A E decay) G.spacing_pos _
    (spectatorVacuum_read (x := x) (H := H) G A E decay)
    B.realPacket (stationaryExteriorPartnerLevels G A B E hmargin τ hτ) m i j

theorem vacuum_unthinned (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    {m : ℕ} (hm : 0 < m) (ht : τ m = 1) (i j : PartnerLevelRows d D m) :
    (contact G A B E hmargin decay τ hτ).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then visitVacuumMatrix d (gates (F := F) G A E) m i.1 j.1 else 0 := by
  rw [vacuum_read G A B E hmargin decay τ hτ m i j]
  by_cases he : exteriorFallback d m
  · have hs := exterior_sizes G E he
    let M := ExteriorFinite.M (exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2)
    rw [stationaryExteriorPartnerLevels, dite_eq_left he]
    change stationaryLabeledContact _ M (.inl i.1,i.2) (.inl j.1,j.2) = _
    rw [stationaryLabeledContact_read]
    have hread : visitVacuumMatrix d (gates (F := F) G A E) m i.1 j.1 = M (.inl i.1) (.inl j.1) :=
      actualExterior_read (F := F) G A E he (.inl i.1) (.inl j.1)
    simp only [hread, Subtype.ext_iff]
  · rw [stationaryExteriorPartnerLevels, dite_eq_right he]
    change (levels G A B τ hτ m).gate (.inl i) (.inl j) = _
    rw [← B.vacuum_read G A decay τ hτ m i j, B.vacuum_unthinned G A decay τ hτ hm ht]
    have hread : visitVacuumMatrix d (gates (F := F) G A E) m i.1 j.1 =
        visitVacuumMatrix d (stationaryGates G A F) m i.1 j.1 :=
      stationaryGatesWithExterior_vacuum_unchanged G A E he j.1 (m,i.1.val,0)
    rw [hread]

theorem vacuum_ground (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    (contact G A B E hmargin decay τ hτ).coefficients (partnerSlotAddress (groundVac d D))
      (partnerSlotAddress (groundVac d D)) = 1 := by
  let i : PartnerLevelRows d D 0 := (partnerGroundIndex d D).2
  change (contact G A B E hmargin decay τ hτ).coefficients (PartnerWalk.emptyAddress 0 i.1 i.2.val)
    (PartnerWalk.emptyAddress 0 i.1 i.2.val) = 1
  rw [vacuum_read G A B E hmargin decay τ hτ 0 i i,
    stationaryExteriorPartnerLevels, dite_eq_right (show ¬ exteriorFallback d 0 from fun he => he.1.false)]
  change (levels G A B τ hτ 0).gate (.inl i) (.inl i) = 1
  rw [← B.vacuum_read G A decay τ hτ 0 i i]
  exact B.vacuum_ground G A decay τ hτ

def comparison := contact G A B E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

def transmitted := contact G A B E hmargin decay (StationaryPartnerDesign.physicalTransmission P) (StationaryPartnerDesign.physicalTransmission_bounds P)

theorem transmitted_vacuum_crossing {m : ℕ} (hm : PartnerPorts.crosses s m)
    (i j : PartnerLevelRows d D m) :
    (transmitted G A B E hmargin decay).coefficients (PartnerWalk.emptyAddress m i.1 i.2.val)
      (PartnerWalk.emptyAddress m j.1 j.2.val) =
      if i.2.val = j.2.val then
        (stationaryPartnerReturn G A F).entry m (P.transmission m) i.1 j.1 else 0 := by
  unfold transmitted
  rw [vacuum_read G A B E hmargin decay,
    stationaryExteriorPartnerLevels_crossing G A B E hmargin _ _ hm]
  simp only [StationaryPartnerDesign.physicalTransmission, ite_eq_left hm]

private def propagation (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    PartnerExitPropagation x d D H (contact G A B E hmargin decay τ hτ).map :=
  partnerExitPropagation x H d G.spacing_pos (gates (F := F) G A E) (stationaryGatesWithExterior_decay G A E decay) D
    (matrix G A B E hmargin decay τ hτ) (vacuum_ground G A B E hmargin decay τ hτ)

theorem comparison_decay (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ‖(propagation G A B E hmargin decay (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩)).matrix m ^ n‖) atTop (𝓝 0) :=
  partnerVacuumReturn_ordinary_decay d (gates (F := F) G A E) (stationaryGatesWithExterior_decay G A E decay) D (matrix G A B E hmargin decay _ _) hm
    (vacuum_unthinned G A B E hmargin decay _ _ hm rfl)

theorem transmitted_decay (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ‖(propagation G A B E hmargin decay (physicalTransmission P)
      (physicalTransmission_bounds P)).matrix m ^ n‖) atTop (𝓝 0) := by
  by_cases hc : PartnerPorts.crosses s m
  · let R := stationaryPartnerReturn G A F
    let M : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ :=
      Matrix.of (R.entry m (P.transmission m))
    have hmatrix : (propagation G A B E hmargin decay (physicalTransmission P)
        (physicalTransmission_bounds P)).matrix m = partnerLabelReturn d D m M :=
      partnerVacuumReturn_of_label_read d D
        (matrix G A B E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P)) m M
        (transmitted_vacuum_crossing G A B E hmargin decay hc)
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
  · exact partnerVacuumReturn_ordinary_decay d (gates (F := F) G A E) (stationaryGatesWithExterior_decay G A E decay) D
      (matrix G A B E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P)) hm
      (vacuum_unthinned G A B E hmargin decay _ _ hm (ite_eq_right hc))

/-- Both strong exits on the same augmented body and physical free
shift. All positive levels inherit decay from the ordinary walk. -/
theorem both_exits :
    ∃ out outPhys : Unitary (partnerBodyHilbert x d D) x.H,
      let Y := walk (x := x) (H := H) G A E decay
      (∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          (((comparison G A B E hmargin decay).map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop
            (𝓝 (out v))) ∧
      ∀ v, Tendsto (fun n : ℕ =>
        Y.S.symm^[n] ((partnerEmpty x d D).toContinuousLinearMap.adjoint
          (((transmitted G A B E hmargin decay).map.trans (partnerBodyFree x d D Y.S))^[n] v))) atTop
            (𝓝 (outPhys v)) :=
  partnerBothExits x d D (walk (x := x) (H := H) G A E decay) G.spacing_pos
    (comparison G A B E hmargin decay) (transmitted G A B E hmargin decay)
    (propagation G A B E hmargin decay _ _) (propagation G A B E hmargin decay _ _)
    (comparison_decay G A B E hmargin decay) (transmitted_decay G A B E hmargin decay)

end StationaryExterior

end QG.Scalar.Microscopic
