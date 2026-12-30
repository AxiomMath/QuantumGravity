import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerChargedComparison
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerCrossingBounds

/-! Uniform comparison on the whole augmented field. The common
charged frames control even the nonempty incoming spectator slots. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 1200000

open private addressEmbedding from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFiniteFrame
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks
open private ChargedFrame ChargedFrame.finite ChargedFrame.coordinates ChargedFrame.gate
  chargedFrameAt chargedFrameAt_level levelChargedFrame emptyChargedFrame
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts
open private norm_le_one_of_gram from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerVacuumBound

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {g : Gates F d}

private def evaluateChargedFrame {p : ℝ} (K : ChargedFrame d D p)
    (i j : PartnerSlotIndex d D) : ℂ :=
  let _ := ChargedFrame.finite K
  let e := (Function.Embedding.subtype (· ∈ partnerFrameRows (ChargedFrame.coordinates K))).trans addressEmbedding
  extendContact e (embedPartnerBlock (partnerFrameMatrix (ChargedFrame.coordinates K)) (ChargedFrame.gate K))
    (partnerSlotAddress i) (partnerSlotAddress j)

private theorem levelContact_entry (Y : Walk x H g) (hs : 0 < spacing s)
    (v₀ : Y.slot.rem.E) (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w) (L : ∀ m, PartnerLevelGate P g m)
    {p : ℝ} {i j : PartnerSlotIndex d D}
    (hi : (partnerSlotAddress i).price = p) (hj : (partnerSlotAddress j).price = p) :
    (partnerLevelContactFrames Y hs v₀ hv₀ hreal L).toBlocks.entry
      (partnerSlotAddress i) (partnerSlotAddress j) =
      evaluateChargedFrame (chargedFrameAt Y hs v₀ hv₀ hreal L p) i j := by
  rw [PartnerContactBlocks.entry_at_price _ hi hj]
  rfl

private theorem extendContact_sub_read {S : Finset (PartnerSlotIndex d D)}
    (M N : Matrix S S ℂ) (i j : PartnerSlotIndex d D) :
    let e := (Function.Embedding.subtype (· ∈ S)).trans addressEmbedding
    extendContact e M (partnerSlotAddress i) (partnerSlotAddress j) -
      extendContact e N (partnerSlotAddress i) (partnerSlotAddress j) =
      if hj : j ∈ S then if hi : i ∈ S then (M - N) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  let e : S ↪ PartnerWalk.Address d D :=
    (Function.Embedding.subtype (· ∈ S)).trans addressEmbedding
  have hmem (q : PartnerSlotIndex d D) : partnerSlotAddress q ∈ Set.range e ↔ q ∈ S := by
    constructor
    · rintro ⟨a, ha⟩
      exact slotAddress_injective ha ▸ a.property
    · intro h
      exact ⟨⟨q, h⟩, rfl⟩
  change extendContact e M _ _ - extendContact e N _ _ = _
  by_cases hj : j ∈ S
  · rw [dite_eq_left hj]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      change extendContact e M (e ⟨i, hi⟩) (e ⟨j, hj⟩) -
        extendContact e N (e ⟨i, hi⟩) (e ⟨j, hj⟩) = _
      rw [extendContact_active, extendContact_active]
      rfl
    · rw [dite_eq_right hi, extendContact_outside_left e M (mt (hmem i).mp hi),
        extendContact_outside_left e N (mt (hmem i).mp hi), sub_self]
  · rw [dite_eq_right hj, extendContact_outside_right e M (mt (hmem j).mp hj),
      extendContact_outside_right e N (mt (hmem j).mp hj), sub_self]

private theorem embedPartnerBlock_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (E : Matrix κ ι ℂ) (M N : Matrix ι ι ℂ) (hE : Eᴴ * E = 1) :
    ‖embedPartnerBlock E M - embedPartnerBlock E N‖ ≤ ‖M - N‖ := by
  rw [show embedPartnerBlock E M - embedPartnerBlock E N = E * (M - N) * Eᴴ by
    rw [embedPartnerBlock, embedPartnerBlock, Matrix.mul_sub, Matrix.sub_mul]
    abel]
  have h₁ : ‖E‖ ≤ 1 := norm_le_one_of_gram E hE
  have h₂ : ‖Eᴴ‖ ≤ 1 := Matrix.l2_opNorm_conjTranspose E ▸ h₁
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)))

namespace StationaryExterior

open private Axis Outgoing crossingLevel crossingOutput_eq crossingIndex_gate levels_crossing
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
open private spectatorVacuum spectatorVacuum_read matrix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private levels_other from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerColumns
open private indexReorder from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerGateEmbedding
open private submatrix_opNorm_le from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactOutgoingBound
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private theorem unitTransmission_bounds (m : ℕ) :
    (fun _ : ℕ => (1 : ℝ)) m ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩

private theorem levels_noncrossing {m : ℕ} (hc : ¬ PartnerPorts.crosses s m) :
    stationaryExteriorPartnerLevels G A B E hmargin (physicalTransmission P)
      (physicalTransmission_bounds P) m =
    stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1)
      unitTransmission_bounds m := by
  unfold stationaryExteriorPartnerLevels
  split_ifs with he
  · rfl
  · exact congrArg (fun L => L.transfer
      (stationaryGatesWithExterior_vacuum_unchanged G A E he))
      (levels_other G A B hc)

private abbrev CrossingRows (m : ℕ) :=
  PartnerLevelRows d D m ⊕ Outgoing (D := D) G A (F := F) m

private def crossingMatrix (m : ℕ) (τ : ℝ) :
    Matrix (CrossingRows (F := F) (D := D) G A m) (CrossingRows (F := F) (D := D) G A m) ℂ :=
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  let e : Axis (D := D) G A (F := F) m ≃ CrossingRows (F := F) (D := D) G A m := indexReorder
  (stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G A F m τ)).submatrix e.symm e.symm

include B in
private theorem crossingMatrix_norm_le {m : ℕ} (hc : PartnerPorts.crosses s m) :
    ‖crossingMatrix (F := F) (D := D) G A m (P.transmission m) - crossingMatrix (F := F) (D := D) G A m 1‖ ≤
      5 * Real.sqrt (1 - P.transmission m) := by
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  let e : Axis (D := D) G A (F := F) m ≃ CrossingRows (F := F) (D := D) G A m := indexReorder
  let Q := stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G A F m (P.transmission m))
  let M := stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G A F m 1)
  change ‖(Q - M).submatrix e.symm e.symm‖ ≤ _
  apply (submatrix_opNorm_le e.symm.toEmbedding (Q - M)).trans
  dsimp only [Q, M]
  rw [stationaryThinnedOrdinaryReduced_one]
  exact (stationaryLabeledPartner_contact_norm_le G A F
      (partnerCrosses_ordinary B.crossingLow B.crossingHigh hc)
      ⟨partnerExit_transmission_pos x d D P hc, (P.transmissionBounds m hc).2⟩ Λ)

private def crossingEmbedding {m : ℕ} (hc : PartnerPorts.crosses s m) :
    Outgoing (D := D) G A (F := F) m ↪ PartnerOutputIndex P m :=
  (crossingLevel G A B E hc (τ := 1) ⟨zero_le_one, le_rfl⟩).output

include decay in
private theorem crossingGram {m : ℕ} (hc : PartnerPorts.crosses s m) :
    let f := partnerLevelFrame (crossingEmbedding G A B E hc) G.spacing_pos
    let M := partnerFrameMatrix f
    Mᴴ * M = 1 :=
  partnerLevelFrame_gram (walk (x := x) (H := H) G A E decay)
    (crossingEmbedding G A B E hc) G.spacing_pos
    (crossingLevel G A B E hc (τ := 1) ⟨zero_le_one, le_rfl⟩).nonempty _
    (spectatorVacuum_read (x := x) (H := H) G A E decay)

private theorem crossingPrice {m : ℕ} (hc : PartnerPorts.crosses s m)
    (i : PartnerSlotIndex d D)
    (hi : i ∈ partnerFrameRows (partnerLevelFrame (crossingEmbedding G A B E hc) G.spacing_pos)) :
    (partnerSlotAddress i).price = PartnerWalk.levelPrice d m := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  exact partnerLevelFrame_price _ _ (crossingLevel G A B E hc (τ := 1) ⟨zero_le_one, le_rfl⟩).active _ _ hj

private def evaluateFrameGate (hs : 0 < spacing s) {m : ℕ} {Out : Type}
    [Fintype Out] (eOut : Out ↪ PartnerOutputIndex P m)
    (M : Matrix (PartnerLevelRows d D m ⊕ Out) (PartnerLevelRows d D m ⊕ Out) ℂ)
    (i j : PartnerSlotIndex d D) : ℂ :=
  let f := partnerLevelFrame eOut hs
  let e := (Function.Embedding.subtype (· ∈ partnerFrameRows f)).trans addressEmbedding
  extendContact e (embedPartnerBlock (partnerFrameMatrix f) M)
    (partnerSlotAddress i) (partnerSlotAddress j)

private def evaluateLevelGate (hs : 0 < spacing s) {m : ℕ} (L : PartnerLevelGate P g m)
    (i j : PartnerSlotIndex d D) : ℂ :=
  @evaluateFrameGate _ _ _ _ _ _ _ _ _ hs m L.Out L.finite L.output L.gate i j

private theorem crossingGate_eq {m : ℕ} (hc : PartnerPorts.crosses s m)
    {τ : ℝ} (ht : τ ∈ Set.Icc 0 1) :
    (crossingLevel G A B E hc ht).gate = crossingMatrix (F := F) (D := D) G A m τ := by
  ext i j
  change CrossingRows (F := F) (D := D) G A m at i j
  let e : Axis (D := D) G A (F := F) m ≃ CrossingRows (F := F) (D := D) G A m := indexReorder
  have h := crossingIndex_gate G A B E hc ht (e.symm i) (e.symm j)
  change (crossingLevel G A B E hc ht).gate (e (e.symm i)) (e (e.symm j)) = _ at h
  change (crossingLevel G A B E hc ht).gate i j =
    stationaryLabeledContact {a : Option D.Index // PartnerWalk.legal s m a}
      (stationaryThinnedOrdinaryReduced G A F m τ) (e.symm i) (e.symm j)
  have hi := e.apply_symm_apply i
  have hj := e.apply_symm_apply j
  exact (congrArg₂ (fun a b : CrossingRows (F := F) (D := D) G A m =>
    (crossingLevel G A B E hc ht).gate a b) hi hj).symm.trans h

private theorem evaluateLevelGate_crossing {m : ℕ} (hc : PartnerPorts.crosses s m)
    {τ : ℝ} (ht : τ ∈ Set.Icc 0 1) (i j : PartnerSlotIndex d D) :
    let f := partnerLevelFrame (crossingEmbedding G A B E hc) G.spacing_pos
    let e := (Function.Embedding.subtype (· ∈ partnerFrameRows f)).trans addressEmbedding
    evaluateLevelGate G.spacing_pos (crossingLevel G A B E hc ht) i j =
      extendContact e (embedPartnerBlock (partnerFrameMatrix f) (crossingMatrix (F := F) (D := D) G A m τ))
        (partnerSlotAddress i) (partnerSlotAddress j) := by
  let K := crossingLevel G A B E hc ht
  change @evaluateFrameGate _ _ _ _ _ _ _ _ _ G.spacing_pos m
    (Outgoing (F := F) (D := D) G A m) K.finite K.output K.gate i j =
    evaluateFrameGate G.spacing_pos (crossingEmbedding G A B E hc)
      (crossingMatrix (F := F) (D := D) G A m τ) i j
  have he : K.output = crossingEmbedding G A B E hc := crossingOutput_eq G A B E hc ht
  have hg : K.gate = crossingMatrix (F := F) (D := D) G A m τ :=
    crossingGate_eq G A B E hc ht
  have hfinite : K.finite = (inferInstance : Fintype (Outgoing (F := F) (D := D) G A m)) :=
    Subsingleton.elim _ _
  rw [hfinite, he, hg]

private theorem matrix_read {p : ℝ} {i j : PartnerSlotIndex d D}
    (hi : (partnerSlotAddress i).price = p) (hj : (partnerSlotAddress j).price = p)
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    (matrix G A B E hmargin decay τ hτ).entry (partnerSlotAddress i) (partnerSlotAddress j) =
      if h : ∃ m, PartnerWalk.levelPrice d m = p then
        evaluateLevelGate G.spacing_pos
          (stationaryExteriorPartnerLevels G A B E hmargin τ hτ h.choose) i j
      else evaluateChargedFrame (emptyChargedFrame (d := d) (D := D) p) i j := by
  change (partnerLevelContactFrames (walk (x := x) (H := H) G A E decay) G.spacing_pos
    (spectatorVacuum (x := x) (H := H) G A E decay)
    (spectatorVacuum_read (x := x) (H := H) G A E decay) B.realPacket
    (stationaryExteriorPartnerLevels G A B E hmargin τ hτ)).toBlocks.entry
    (partnerSlotAddress i) (partnerSlotAddress j) = _
  rw [levelContact_entry _ _ _ _ _ _ hi hj]
  by_cases he : ∃ m, PartnerWalk.levelPrice d m = p
  · rw [dite_eq_left he, chargedFrameAt, dite_eq_left he]
    rfl
  · rw [dite_eq_right he, chargedFrameAt, dite_eq_right he]

private abbrev matrixTransmitted :=
  matrix G A B E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P)

private abbrev matrixComparison :=
  matrix G A B E hmargin decay (fun _ => 1) unitTransmission_bounds

open private partnerMatrixUnitary partnerMatrixUnitary_single from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private iterate_difference_le from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds

private def coordinatesDifference :
    (lp (fun _ : PartnerSlotIndex d D =>
      (walk (x := x) (H := H) G A E decay).slot.rem.E) 2) →L[ℂ]
    (lp (fun _ : PartnerSlotIndex d D =>
      (walk (x := x) (H := H) G A E decay).slot.rem.E) 2) :=
  (partnerMatrixUnitary (walk G A E decay) (matrixTransmitted G A B E hmargin decay)).toLinearIsometry.toContinuousLinearMap -
    (partnerMatrixUnitary (walk G A E decay) (matrixComparison G A B E hmargin decay)).toLinearIsometry.toContinuousLinearMap

private theorem coordinatesDifference_read (i j : PartnerSlotIndex d D)
    (v : (walk (x := x) (H := H) G A E decay).slot.rem.E) :
    coordinatesDifference G A B E hmargin decay (lp.single 2 j v) i =
      ((matrixTransmitted G A B E hmargin decay).entry (partnerSlotAddress i) (partnerSlotAddress j) -
        (matrixComparison G A B E hmargin decay).entry (partnerSlotAddress i) (partnerSlotAddress j)) • v := by
  change (partnerMatrixUnitary (walk G A E decay) (matrixTransmitted G A B E hmargin decay) (lp.single 2 j v)) i -
    (partnerMatrixUnitary (walk G A E decay) (matrixComparison G A B E hmargin decay) (lp.single 2 j v)) i = _
  rw [partnerMatrixUnitary_single, partnerMatrixUnitary_single, sub_smul]

private theorem coordinatesDifference_crossCharge (i j : PartnerSlotIndex d D)
    (v : (walk (x := x) (H := H) G A E decay).slot.rem.E)
    (h : (partnerSlotAddress i).price ≠ (partnerSlotAddress j).price) :
    coordinatesDifference G A B E hmargin decay (lp.single 2 j v) i = 0 := by
  rw [coordinatesDifference_read, not_ne_iff.mp (mt ((matrixTransmitted G A B E hmargin decay).charge _ _) h),
    not_ne_iff.mp (mt ((matrixComparison G A B E hmargin decay).charge _ _) h), sub_self, zero_smul]

private theorem matrix_read_at_level {m : ℕ} {i j : PartnerSlotIndex d D}
    (hi : (partnerSlotAddress i).price = PartnerWalk.levelPrice d m)
    (hj : (partnerSlotAddress j).price = PartnerWalk.levelPrice d m)
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    (matrix G A B E hmargin decay τ hτ).entry (partnerSlotAddress i) (partnerSlotAddress j) =
      evaluateLevelGate G.spacing_pos (stationaryExteriorPartnerLevels G A B E hmargin τ hτ m) i j := by
  have hm : ∃ n, PartnerWalk.levelPrice d n = PartnerWalk.levelPrice d m := ⟨m, rfl⟩
  have hn : hm.choose = m := (partnerLevelPrice_strictMono (d := d) G.spacing_pos).injective hm.choose_spec
  rw [matrix_read G A B E hmargin decay hi hj, dite_eq_left hm, hn]

private abbrev LevelFrame {m : ℕ} (hc : PartnerPorts.crosses s m) :=
  partnerLevelFrame (crossingEmbedding G A B E hc) G.spacing_pos

private abbrev LevelRows {m : ℕ} (hc : PartnerPorts.crosses s m) :=
  partnerFrameRows (LevelFrame G A B E hc)

private def embeddedCrossing {m : ℕ} (hc : PartnerPorts.crosses s m) (τ : ℝ) :
    Matrix (LevelRows G A B E hc) (LevelRows G A B E hc) ℂ :=
  embedPartnerBlock (partnerFrameMatrix (LevelFrame G A B E hc))
    (crossingMatrix (F := F) (D := D) G A m τ)

include decay in
private theorem embeddedCrossing_difference_le {m : ℕ} (hc : PartnerPorts.crosses s m) :
    ‖embeddedCrossing G A B E hc (P.transmission m) - embeddedCrossing G A B E hc 1‖ ≤
      5 * Real.sqrt (1 - P.transmission m) := by
  let W : Matrix (LevelRows G A B E hc) (CrossingRows (F := F) (D := D) G A m) ℂ :=
    partnerFrameMatrix (LevelFrame G A B E hc)
  let M := crossingMatrix (F := F) (D := D) G A m (P.transmission m)
  let N := crossingMatrix (F := F) (D := D) G A m 1
  have hgram : Wᴴ * W = 1 := crossingGram (x := x) (H := H) G A B E decay hc
  have hbound : ‖M - N‖ ≤ 5 * Real.sqrt (1 - P.transmission m) :=
    crossingMatrix_norm_le G A B hc
  have he : ‖embedPartnerBlock W M - embedPartnerBlock W N‖ ≤ ‖M - N‖ :=
    embedPartnerBlock_sub_le W M N hgram
  exact he.trans hbound

private theorem matrix_read_at_crossing {m : ℕ} (hc : PartnerPorts.crosses s m)
    {i j : PartnerSlotIndex d D}
    (hi : (partnerSlotAddress i).price = PartnerWalk.levelPrice d m)
    (hj : (partnerSlotAddress j).price = PartnerWalk.levelPrice d m)
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) :
    let e := (Function.Embedding.subtype (· ∈ LevelRows G A B E hc)).trans addressEmbedding
    (matrix G A B E hmargin decay τ hτ).entry (partnerSlotAddress i) (partnerSlotAddress j) =
      extendContact e (embeddedCrossing G A B E hc (τ m)) (partnerSlotAddress i) (partnerSlotAddress j) := by
  rw [matrix_read_at_level G A B E hmargin decay hi hj, levels_crossing G A B E hmargin hc]
  exact evaluateLevelGate_crossing G A B E hc (hτ m) i j

private theorem coordinatesDifference_at_crossing {m : ℕ} (hc : PartnerPorts.crosses s m)
    (i j : PartnerSlotIndex d D) (v : (walk (x := x) (H := H) G A E decay).slot.rem.E)
    (hj : (partnerSlotAddress j).price = PartnerWalk.levelPrice d m) :
    let S := LevelRows G A B E hc
    let M := embeddedCrossing G A B E hc (P.transmission m) - embeddedCrossing G A B E hc 1
    coordinatesDifference G A B E hmargin decay (lp.single 2 j v) i =
      if hjS : j ∈ S then if hiS : i ∈ S then M ⟨i, hiS⟩ ⟨j, hjS⟩ • v else 0 else 0 := by
  dsimp only
  by_cases hi : (partnerSlotAddress i).price = PartnerWalk.levelPrice d m
  · rw [coordinatesDifference_read, matrixTransmitted, matrixComparison,
      matrix_read_at_crossing G A B E hmargin decay hc hi hj
        (physicalTransmission P) (physicalTransmission_bounds P),
      matrix_read_at_crossing G A B E hmargin decay hc hi hj (fun _ => 1) unitTransmission_bounds]
    simp only [physicalTransmission, ite_eq_left hc]
    rw [extendContact_sub_read]
    split_ifs <;> simp only [zero_smul]
  · have his : i ∉ LevelRows G A B E hc := fun h => hi (crossingPrice G A B E hc i h)
    rw [coordinatesDifference_crossCharge G A B E hmargin decay i j v (fun h => hi (h.trans hj))]
    by_cases hjs : j ∈ LevelRows G A B E hc <;> simp only [his, hjs, dite_true, dite_false]

private theorem coordinatesDifference_norm_le
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ m, PartnerPorts.crosses s m → 5 * Real.sqrt (1 - P.transmission m) ≤ R) :
    ‖coordinatesDifference G A B E hmargin decay‖ ≤ R := by
  classical
  apply chargedOperator_norm_le_of_matrices (fun i : PartnerSlotIndex d D => (partnerSlotAddress i).price) _ hR
  intro p
  by_cases hp : ∃ m, PartnerWalk.levelPrice d m = p
  · obtain ⟨m, rfl⟩ := hp
    by_cases hc : PartnerPorts.crosses s m
    · refine ⟨LevelRows G A B E hc, embeddedCrossing G A B E hc (P.transmission m) -
        embeddedCrossing G A B E hc 1, ?_, crossingPrice G A B E hc, ?_⟩
      · exact (embeddedCrossing_difference_le G A B E decay hc).trans (hbound m hc)
      · exact coordinatesDifference_at_crossing G A B E hmargin decay hc
    · refine ⟨∅, 0, by simpa using hR, by simp, ?_⟩
      intro i j v hj
      simp only [Finset.notMem_empty, dite_false]
      by_cases hi : (partnerSlotAddress i).price = PartnerWalk.levelPrice d m
      · rw [coordinatesDifference_read, matrixTransmitted, matrixComparison,
          matrix_read_at_level G A B E hmargin decay hi hj (physicalTransmission P) (physicalTransmission_bounds P),
          matrix_read_at_level G A B E hmargin decay hi hj (fun _ => 1) unitTransmission_bounds,
          levels_noncrossing G A B E hmargin hc, sub_self, zero_smul]
      · exact coordinatesDifference_crossCharge G A B E hmargin decay i j v (fun h => hi (h.trans hj))
  · refine ⟨∅, 0, by simpa using hR, by simp, ?_⟩
    intro i j v hj
    simp only [Finset.notMem_empty, dite_false]
    by_cases hi : (partnerSlotAddress i).price = p
    · rw [coordinatesDifference_read, matrixTransmitted, matrixComparison,
        matrix_read G A B E hmargin decay hi hj (physicalTransmission P) (physicalTransmission_bounds P),
        matrix_read G A B E hmargin decay hi hj (fun _ => 1) unitTransmission_bounds,
        dite_eq_right hp, dite_eq_right hp, sub_self, zero_smul]
    · exact coordinatesDifference_crossCharge G A B E hmargin decay i j v (fun h => hi (h.trans hj))

/-- A uniform bound over the crossing levels controls both signed
contacts on the whole installed augmented field. -/
theorem compareContact {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ m, PartnerPorts.crosses s m → 5 * Real.sqrt (1 - P.transmission m) ≤ R)
    (v : (partnerBodyHilbert x d D).E) :
    ‖(transmitted G A B E hmargin decay).map v - (comparison G A B E hmargin decay).map v‖ ≤ R * ‖v‖ ∧
    ‖(transmitted G A B E hmargin decay).map.symm v -
        (comparison G A B E hmargin decay).map.symm v‖ ≤ R * ‖v‖ := by
  let Y := walk (x := x) (H := H) G A E decay
  let C := partnerSlotCoordinates (D := D) Y
  let U := (transmitted G A B E hmargin decay).map
  let V := (comparison G A B E hmargin decay).map
  have hm (M : PartnerContactMatrix d D) (u : (partnerBodyHilbert x d D).E) :
      C (partnerContactUnitary Y M u) = partnerMatrixUnitary Y M (C u) := by
    change C (C.symm (partnerMatrixUnitary Y M (C u))) = _
    exact C.apply_symm_apply _
  have hforward (u : (partnerBodyHilbert x d D).E) : ‖U u - V u‖ ≤ R * ‖u‖ := by
    change ‖partnerContactUnitary Y (matrixTransmitted G A B E hmargin decay) u -
      partnerContactUnitary Y (matrixComparison G A B E hmargin decay) u‖ ≤ _
    rw [← C.norm_map, map_sub C, hm, hm, ← C.norm_map u]
    change ‖coordinatesDifference G A B E hmargin decay (C u)‖ ≤ R * ‖C u‖
    exact ((coordinatesDifference G A B E hmargin decay).le_opNorm (C u)).trans
      (mul_le_mul_of_nonneg_right (coordinatesDifference_norm_le G A B E hmargin decay hR hbound) (norm_nonneg _))
  refine ⟨hforward v, ?_⟩
  change ‖U.symm v - V.symm v‖ ≤ R * ‖v‖
  have h := hforward (V.symm v)
  rw [V.apply_symm_apply, V.symm.norm_map] at h
  rw [← U.norm_map (U.symm v - V.symm v), map_sub U, U.apply_symm_apply, norm_sub_rev]
  exact h

/-- Iteration through either sign of the installed common free step
loses at most the number of steps times the uniform contact bound. -/
theorem compareVisit_iterate {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ m, PartnerPorts.crosses s m → 5 * Real.sqrt (1 - P.transmission m) ≤ R)
    (v : (partnerBodyHilbert x d D).E) (n : ℕ) :
    let Y := walk (x := x) (H := H) G A E decay
    let S := partnerBodyFree x d D Y.S
    let U := (transmitted G A B E hmargin decay).map.trans S
    let V := (comparison G A B E hmargin decay).map.trans S
    ‖U^[n] v - V^[n] v‖ ≤ n * R * ‖v‖ ∧
      ‖U.symm^[n] v - V.symm^[n] v‖ ≤ n * R * ‖v‖ := by
  dsimp only
  generalize hS : partnerBodyFree x d D (walk (x := x) (H := H) G A E decay).S = S
  let U := (transmitted G A B E hmargin decay).map
  let V := (comparison G A B E hmargin decay).map
  have hsum : (∑ _ ∈ Finset.range n, R * ‖v‖) = n * R * ‖v‖ := by simp [mul_assoc]
  have hnorm (A : Unitary (partnerBodyHilbert x d D) (partnerBodyHilbert x d D)) (j : ℕ) :
      ‖A^[j] v‖ = ‖v‖ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', A.norm_map, ih]
  rw [← hsum]
  constructor
  · refine iterate_difference_le (U.trans S) (V.trans S) v n (fun _ => R * ‖v‖) ?_
    intro j _
    change ‖S (U ((V.trans S)^[j] v)) -
      S (V ((V.trans S)^[j] v))‖ ≤ _
    rw [← map_sub S, S.norm_map]
    exact (compareContact G A B E hmargin decay hR hbound _).1.trans
      (le_of_eq (congrArg (R * ·) (hnorm (V.trans S) j)))
  · refine iterate_difference_le (U.trans S).symm (V.trans S).symm v n (fun _ => R * ‖v‖) ?_
    intro j _
    change ‖U.symm (S.symm (((V.trans S).symm)^[j] v)) -
      V.symm (S.symm (((V.trans S).symm)^[j] v))‖ ≤ _
    exact (compareContact G A B E hmargin decay hR hbound _).2.trans
      (le_of_eq (congrArg (R * ·) ((S.symm.norm_map _).trans (hnorm (V.trans S).symm j))))

end StationaryExterior

end QG.Scalar.Microscopic
