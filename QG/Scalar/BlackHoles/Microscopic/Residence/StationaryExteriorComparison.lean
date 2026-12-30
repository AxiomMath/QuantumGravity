import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerVacuumBound
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactFrameNorm
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelAction

/-! Forward and inverse contact comparisons on every incoming vacuum
column in the installed augmented field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

set_option maxHeartbeats 1500000

open private spectatorVacuum spectatorVacuum_read from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private ordinaryOutAddress from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerContact
open private indexReorder from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding
open private partnerSlotColumn_address from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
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

private abbrev Label (m : ℕ) := {a : Option D.Index // PartnerWalk.legal s m a}
private abbrev Axis (m : ℕ) := (Fin (dimension d m) ⊕ StationaryActiveOutgoing G A F m) × Label (D := D) m

private def crossingLevel {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) : PartnerLevelGate P (stationaryGatesWithExterior (F := F) G A E) m :=
  (stationaryPartnerOrdinaryLevel P G A (stationaryPartnerCrossing_disjoint P G A
    B.lengthPositive B.ordinaryPorts B.partnerLower B.partnerUpper)
    (partnerCrosses_ordinary B.crossingLow B.crossingHigh hc) hτ).transfer
    (stationaryGatesWithExterior_vacuum_unchanged G A E (fun he => he.2.2.2.not_ge hc.2))

private theorem levels_crossing {m : ℕ} (hc : PartnerPorts.crosses s m) (τ : ℕ → ℝ)
    (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    stationaryExteriorPartnerLevels G A B E hmargin τ hτ m = crossingLevel G A B E hc (hτ m) := by
  rw [stationaryExteriorPartnerLevels, dite_eq_right (show ¬exteriorFallback d m
    from fun he => he.2.2.2.not_ge hc.2), stationaryPartnerLevels_ordinary]
  · rfl

private def crossingFrame {m : ℕ} (hc : PartnerPorts.crosses s m)
    (j : Axis (D := D) G A (F := F) m) : Iso (Y (x := x) (H := H) G A E decay).slot.rem (partnerBodyHilbert x d D) :=
  partnerLevelColumn (Y (x := x) (H := H) G A E decay)
    (crossingLevel G A B E hc ⟨zero_le_one,le_rfl⟩).output G.spacing_pos
    (spectatorVacuum (x := x) (H := H) G A E decay)
    (spectatorVacuum_read (x := x) (H := H) G A E decay) (indexReorder j)

private def incoming {m : ℕ} : PartnerLevelRows d D m ↪ Axis (D := D) G A (F := F) m :=
  ⟨fun j => (.inl j.1,j.2), fun a b h => by
    change ((.inl a.1,a.2) : Axis (D := D) G A (F := F) m) = (.inl b.1,b.2) at h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
      (congrArg (fun a : Axis (D := D) G A (F := F) m => a.2) h)⟩

private theorem crossingFrame_incoming {m : ℕ} (hc : PartnerPorts.crosses s m) (j : PartnerLevelRows d D m) :
    crossingFrame G A B E decay hc (incoming G A j) =
      partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum j) := rfl

private theorem crossingFrame_orthogonal {m : ℕ} (hc : PartnerPorts.crosses s m) :
    OrthogonalFamily ℂ (fun _ : Axis (D := D) G A (F := F) m =>
      (Y (x := x) (H := H) G A E decay).slot.rem.E) (crossingFrame G A B E decay hc) :=
  (partnerLevelColumn_orthogonal _ _ G.spacing_pos _ _
    (crossingLevel G A B E hc ⟨zero_le_one,le_rfl⟩).nonempty).comp indexReorder.injective

private theorem arbitraryLevel_action (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1)
    (m : ℕ) (L : PartnerLevelGate P (stationaryGatesWithExterior (F := F) G A E) m)
    (hL : stationaryExteriorPartnerLevels G A B E hmargin τ hτ m = L)
    (j : PartnerLevelRows d D m ⊕ L.Out)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    let _ := L.finite
    let col := partnerLevelColumn (Y (x := x) (H := H) G A E decay) L.output G.spacing_pos
      (spectatorVacuum (x := x) (H := H) G A E decay)
      (spectatorVacuum_read (x := x) (H := H) G A E decay)
    (contact G A B E hmargin decay τ hτ).map (col j v) = ∑ i, L.gate i j • col i v := by
  subst L
  exact partnerLevelContact_action (Y (x := x) (H := H) G A E decay) G.spacing_pos _
    (spectatorVacuum_read (x := x) (H := H) G A E decay) B.realPacket
    (stationaryExteriorPartnerLevels G A B E hmargin τ hτ) m j v

private theorem reindexFrameAction {K S ι κ : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [Fintype ι] [Fintype κ]
    (U : K → K) (C : κ → S → K) (D₀ : ι → S → K) (e : ι ≃ κ)
    (A₀ : Matrix κ κ ℂ) (B₀ : Matrix ι ι ℂ)
    (hU : ∀ j v, U (C j v) = ∑ i, A₀ i j • C i v)
    (hC : ∀ j v, C (e j) v = D₀ j v) (hA : ∀ i j, A₀ (e i) (e j) = B₀ i j)
    (j : ι) (v : S) : U (D₀ j v) = ∑ i, B₀ i j • D₀ i v := by
  calc
    _ = U (C (e j) v) := congrArg U (hC j v).symm
    _ = ∑ i, A₀ i (e j) • C i v := hU (e j) v
    _ = ∑ i, A₀ (e i) (e j) • C (e i) v := (Equiv.sum_comp e _).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => congrArg₂ (· • ·) (hA i j) (hC i v))

private def crossingIndex {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) :
    Axis (D := D) G A (F := F) m ≃ PartnerLevelRows d D m ⊕
      (crossingLevel G A B E hc hτ).Out :=
  indexReorder

private theorem crossingIndex_gate {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (i j : Axis (D := D) G A (F := F) m) :
    (crossingLevel G A B E hc hτ).gate (crossingIndex G A B E hc hτ i)
      (crossingIndex G A B E hc hτ j) =
    stationaryLabeledContact (Label (D := D) m)
      (stationaryThinnedOrdinaryReduced G A F m τ) i j := by
  let e := crossingIndex G A B E hc hτ
  let Q := stationaryLabeledContact (Label (D := D) m)
    (stationaryThinnedOrdinaryReduced G A F m τ)
  change Q (e.symm (e i)) (e.symm (e j)) = Q i j
  simp only [Equiv.symm_apply_apply]

private abbrev Outgoing (m : ℕ) :=
  StationaryActiveOutgoing G A F m × Label (D := D) m

private def crossingOutput {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) : Outgoing (D := D) G A (F := F) m ↪ PartnerOutputIndex P m :=
  (crossingLevel G A B E hc hτ).output

private theorem crossingOutput_eq {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) :
    crossingOutput G A B E hc hτ = crossingOutput G A B E hc ⟨zero_le_one,le_rfl⟩ := by
  dsimp only [crossingOutput, crossingLevel, PartnerLevelGate.transfer,
    stationaryPartnerOrdinaryLevel, partnerGateOfAddress]

private theorem crossingIndex_column {m : ℕ} (hc : PartnerPorts.crosses s m) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (i : Axis (D := D) G A (F := F) m)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    partnerLevelColumn (Y (x := x) (H := H) G A E decay) (crossingLevel G A B E hc hτ).output
      G.spacing_pos (spectatorVacuum (x := x) (H := H) G A E decay)
      (spectatorVacuum_read (x := x) (H := H) G A E decay)
      (crossingIndex G A B E hc hτ i) v = crossingFrame G A B E decay hc i v := by
  let read := fun e : Outgoing (D := D) G A (F := F) m ↪ PartnerOutputIndex P m =>
    partnerLevelColumn (Y (x := x) (H := H) G A E decay) e G.spacing_pos
      (spectatorVacuum (x := x) (H := H) G A E decay)
      (spectatorVacuum_read (x := x) (H := H) G A E decay) (indexReorder i) v
  have h : read (crossingOutput G A B E hc hτ) =
      read (crossingOutput G A B E hc ⟨zero_le_one,le_rfl⟩) :=
    congrArg read (crossingOutput_eq G A B E hc hτ)
  exact h

private theorem crossingFrame_action {m : ℕ} (hc : PartnerPorts.crosses s m) (τ : ℕ → ℝ)
    (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (j : Axis (D := D) G A (F := F) m)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    (contact G A B E hmargin decay τ hτ).map (crossingFrame G A B E decay hc j v) =
      ∑ i, stationaryLabeledContact (Label (D := D) m)
        (stationaryThinnedOrdinaryReduced G A F m (τ m)) i j • crossingFrame G A B E decay hc i v := by
  let L := crossingLevel G A B E hc (hτ m)
  let _ := L.finite
  exact reindexFrameAction (fun z => (contact G A B E hmargin decay τ hτ).map z)
    (fun i u => partnerLevelColumn (Y (x := x) (H := H) G A E decay) L.output G.spacing_pos
      (spectatorVacuum (x := x) (H := H) G A E decay)
      (spectatorVacuum_read (x := x) (H := H) G A E decay) i u)
    (fun i u => crossingFrame G A B E decay hc i u) (crossingIndex G A B E hc (hτ m)) L.gate
    (stationaryLabeledContact (Label (D := D) m)
      (stationaryThinnedOrdinaryReduced G A F m (τ m)))
    (arbitraryLevel_action G A B E hmargin decay τ hτ m L (levels_crossing G A B E hmargin hc τ hτ))
    (crossingIndex_column G A B E decay hc (hτ m)) (crossingIndex_gate G A B E hc (hτ m)) j v

private def vacuumSum {m : ℕ} :
    (PartnerLevelRows d D m → (Y (x := x) (H := H) G A E decay).slot.rem.E) →ₗ[ℂ]
    (partnerBodyHilbert x d D).E where
  toFun v := ∑ j, partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum j) (v j)
  map_add' v u := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

private theorem vacuumLevel_le_range (m : ℕ) :
    PartnerWalk.vacuumLevel (Y (x := x) (H := H) G A E decay) (partnerBody x d D) m ≤
      (vacuumSum (x := x) (H := H) (D := D) G A E decay (m := m)).range := by
  classical
  apply Submodule.span_le.mpr
  intro v hv
  rcases Set.mem_iUnion.mp hv with ⟨j,hj⟩
  rcases Set.mem_iUnion.mp hj with ⟨a,ha⟩
  obtain ⟨v,rfl⟩ := ha
  by_cases h : PartnerWalk.legal s m a
  · let i : PartnerLevelRows d D m := ⟨j,⟨a,h⟩⟩
    let u : PartnerLevelRows d D m → (Y (x := x) (H := H) G A E decay).slot.rem.E := Pi.single i v
    refine ⟨u,?_⟩
    rw [partnerSlotColumn_address _ (PartnerWalk.emptyAddress m j a) h v]
    change (∑ j, partnerSlotColumn (Y (x := x) (H := H) G A E decay)
      (partnerLevelVacuum j) (u j)) = partnerSlotColumn _ (partnerLevelVacuum i) v
    dsimp only [u]
    rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · simp
  · change (partnerBody x d D m j a) _ ∈ _
    rw [partnerBody_invalid x d D m j a h, zero_apply]
    exact Submodule.zero_mem _

/-- The physical and comparison contacts obey both norm estimates
on the entire incoming vacuum span at a crossing. -/
theorem compareVacuum {m : ℕ} (hc : PartnerPorts.crosses s m)
    (v : (partnerBodyHilbert x d D).E)
    (hv : v ∈ PartnerWalk.vacuumLevel (Y (x := x) (H := H) G A E decay) (partnerBody x d D) m) :
    ‖(transmitted G A B E hmargin decay).map v - (comparison G A B E hmargin decay).map v‖ ≤
      2 * Real.sqrt (1 - P.transmission m) * ‖v‖ ∧
    ‖(transmitted G A B E hmargin decay).map.symm v - (comparison G A B E hmargin decay).map.symm v‖ ≤
      2 * Real.sqrt (1 - P.transmission m) * ‖v‖ := by
  obtain ⟨u,rfl⟩ := vacuumLevel_le_range (x := x) (H := H) (D := D) G A E decay m hv
  let Q := stationaryLabeledContact (Label (D := D) m)
    (stationaryThinnedOrdinaryReduced G A F m (P.transmission m))
  let M := stationaryLabeledContact (Label (D := D) m) (stationaryOrdinaryReduced G A F m)
  have ho := partnerCrosses_ordinary B.crossingLow B.crossingHigh hc
  have hτ := P.transmissionBounds m hc
  have hf := crossingFrame_action G A B E hmargin decay hc (physicalTransmission P) (physicalTransmission_bounds P)
  have hg := crossingFrame_action G A B E hmargin decay hc (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [physicalTransmission, ite_eq_left hc] at hf
  rw [stationaryThinnedOrdinaryReduced_one] at hg
  obtain ⟨h₁,h₂⟩ := stationaryLabeledPartnerVacuum_bound G A F ho hτ (Label (D := D) m)
  have h := partnerContactFrame_vacuum_bounds _ (crossingFrame_orthogonal G A B E decay hc)
    (incoming G A) u (transmitted G A B E hmargin decay).map (comparison G A B E hmargin decay).map Q M
    (stationaryLabeledContact_unitary _ (stationaryThinnedOrdinaryReduced_unitary G A F ho hτ).1
      (stationaryThinnedOrdinaryReduced_unitary G A F ho hτ).2).1
    (stationaryLabeledContact_unitary _ (stationaryOrdinaryReduced_unitary G A F ho).1
      (stationaryOrdinaryReduced_unitary G A F ho).2).1 hf hg h₁ h₂
  simpa only [crossingFrame_incoming, vacuumSum, LinearMap.coe_mk, AddHom.coe_mk] using h

end QG.Scalar.Microscopic.StationaryExterior
