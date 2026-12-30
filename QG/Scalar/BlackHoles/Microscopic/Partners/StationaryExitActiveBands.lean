import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitTrueEnergy

/-! Transfer a uniform lower bound on the physically used words through
both exact augmented contacts and their original strong exits. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private wordInBand bandProjection_exit bandProjection_support vacuumSlot
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks
open private PartnerOutputIndex.slot PartnerOutputIndex.crossingOccupation
  PartnerOutputIndex.crossingCoefficients from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameCoordinates
open private partnerCoefficients partnerCoefficients_support from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private chargedFrameAt levelChargedFrame emptyChargedFrame ChargedFrame.Index
  ChargedFrame.coordinates from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts

variable {c : Constants} {s : IdleLaw.Setting} {d : Mesh s}
variable {x : Realized c} {H : Harmonics} {F : Barrier} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {P : PartnerPorts.Data x H F d D}
variable (β : ℝ)

private theorem wordInBand_add {u v : IdleLaw.Word}
    (hu : wordInBand (s := s) β u) (hv : wordInBand (s := s) β v) : wordInBand (s := s) β (u + v) := by
  intro i hi
  exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hu i) (hv i)

private theorem partnerWords_inBand (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    {w : IdleLaw.Word} (hw : w ∈ P.usedWords) : wordInBand (s := s) β w := by
  intro i hi
  apply hβ.trans
  apply (P.bands i.2 (P.usedLines w hw i hi) _).1
  rw [partnerPortBand_eq_cell d P.spacingPositive]
  exact ⟨by linarith [P.spacingPositive], by linarith [P.spacingPositive]⟩

private theorem coordinateWords_inBand {m : ℕ} (i : PartnerOutputIndex P m)
    (hs : 0 < spacing s) (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    (hraw : wordInBand (s := s) β i.edge.word.val)
    (j : PartnerSlotIndex d D) (hj : j ∈ (i.coordinates hs).support) :
    wordInBand (s := s) β j.2.val := by
  have hj' := Finsupp.mem_support_iff.mp hj
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · rw [PartnerOutputIndex.coordinates, ite_eq_left hc] at hj'
    cases ha : i.carried with
    | none => exact False.elim (hj' (by simp [ha]))
    | some a =>
      simp only [ha, PartnerOutputIndex.crossingCoefficients, Finsupp.finsetSum_apply] at hj'
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
      have he : PartnerOutputIndex.slot i hs (PartnerOutputIndex.crossingOccupation i w) = j := by
        by_contra! hn
        exact hw (Finsupp.single_eq_of_ne (Ne.symm hn))
      subst j
      exact wordInBand_add β hraw (partnerWords_inBand β hβ (partnerCoefficients_support P a w.property))
  · rw [PartnerOutputIndex.coordinates, ite_eq_right hc] at hj'
    have he : PartnerOutputIndex.slot i hs i.edge.word = j := by
      by_contra! hn
      exact hj' (Finsupp.single_eq_of_ne (Ne.symm hn))
    subst j
    exact hraw

private theorem frameWords_inBand (Y : Walk x H g) (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
    (L : ∀ m, PartnerLevelGate P g m) (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    (hraw : ∀ m (i : (L m).Out), wordInBand (s := s) β ((L m).output i).edge.word.val)
    (p : ℝ) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    ∀ (i : B.Index p) j, j ∈ (B.coordinates p i).support → wordInBand (s := s) β j.2.val := by
  change ∀ (i : ChargedFrame.Index (chargedFrameAt Y hs v₀ hv₀ hreal L p)) j,
    j ∈ (ChargedFrame.coordinates (chargedFrameAt Y hs v₀ hv₀ hreal L p) i).support → _
  unfold chargedFrameAt
  by_cases hm : ∃ m, PartnerWalk.levelPrice d m = p
  · rw [dite_eq_left hm]
    rintro (i | i) j hj
    · have he : partnerLevelVacuum i = j :=
        (Finsupp.single_apply_ne_zero.mp (Finsupp.mem_support_iff.mp hj)).1.symm
      subst j
      simp [wordInBand, partnerLevelVacuum, PartnerWalk.vacuumWord]
    · exact coordinateWords_inBand β _ hs hβ (hraw hm.choose i) j hj
  · rw [dite_eq_right hm]
    intro i
    exact i.elim0

private theorem supportedFrame_wordInvariant (B : PartnerContactFrames d D)
    (hB : ∀ p i j, j ∈ (B.coordinates p i).support → wordInBand (s := s) β j.2.val) :
    ∀ i j : PartnerSlotIndex d D,
      B.toBlocks.toMatrix.entry (partnerSlotAddress i) (partnerSlotAddress j) ≠ 0 →
      (wordInBand (s := s) β i.2.val ↔ wordInBand (s := s) β j.2.val) := by
  intro i j hn
  by_cases hij : i = j
  · simp [hij]
  let C := B.toBlocks
  let a := partnerSlotAddress i
  let b := partnerSlotAddress j
  have hab : a ≠ b := fun h => hij (slotAddress_injective h)
  have hp : a.price = b.price := C.toMatrix.charge a b hn
  change C.entry a b ≠ 0 at hn
  rw [C.entry_at_price hp rfl] at hn
  have ha : a ∈ range (C.label b.price) := by
    by_contra ha
    exact hn (by rw [extendContact_outside_left _ _ ha, ite_eq_right hab])
  have hb : b ∈ range (C.label b.price) := by
    by_contra hb
    exact hn (by rw [extendContact_outside_right _ _ hb, ite_eq_right hab])
  have hactive (l : PartnerSlotIndex d D) (hl : partnerSlotAddress l ∈ range (C.label b.price)) :
      wordInBand (s := s) β l.2.val := by
    obtain ⟨k, hk⟩ := hl
    let _ := B.finite b.price
    change partnerSlotAddress k.val = partnerSlotAddress l at hk
    have he := slotAddress_injective hk
    subst l
    obtain ⟨n, _, hmem⟩ := Finset.mem_biUnion.mp k.property
    exact hB b.price n k.val hmem
  exact ⟨fun _ => hactive j hb, fun _ => hactive i ha⟩

namespace StationaryExterior

open private matrix spectatorVacuum spectatorVacuum_read
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private vacuum_bandProjection from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport

open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- A band edge checked on each actual raw output word, and on the
lower partner edge, carries through both original strong exits. -/
theorem exits_roundedBands_of_activeWords (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m)
    (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    (hraw : ∀ τ (hτ : ∀ l, τ l ∈ Icc 0 1) l
      (i : (stationaryExteriorPartnerLevels G A K E hmargin τ hτ l).Out),
      ∀ j ∈ ((stationaryExteriorPartnerLevels G A K E hmargin τ hτ l).output i).edge.word.val.support,
        β ≤ IdleLaw.mass s j.2) :
    let W := data G A K E hmargin decay
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n w k ≠ 0 → ∀ j, β ≤ IdleLaw.center s (frequency c (k j)) := by
  let W := data G A K E hmargin decay
  let Y := walk (x := x) (H := H) G A E decay
  change ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), _
  have hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_vacuum x H d G.spacing_pos
  have hw (τ : ℕ → ℝ) (hτ : ∀ l, τ l ∈ Icc 0 1) :
      let M := matrix G A K E hmargin decay τ hτ
      ∀ i j : PartnerSlotIndex d D, M.entry (partnerSlotAddress i) (partnerSlotAddress j) ≠ 0 →
        (wordInBand (s := s) β i.2.val ↔ wordInBand (s := s) β j.2.val) := by
    let L := stationaryExteriorPartnerLevels G A K E hmargin τ hτ
    let B := partnerLevelContactFrames Y G.spacing_pos (spectatorVacuum G A E decay)
      (spectatorVacuum_read G A E decay) K.realPacket L
    exact supportedFrame_wordInvariant β B
      (frameWords_inBand β Y G.spacing_pos (spectatorVacuum G A E decay)
        (spectatorVacuum_read G A E decay) K.realPacket L hβ (hraw τ hτ))
  let τ : ℕ → ℝ := fun _ => 1
  have hτ (l : ℕ) : τ l ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let M := matrix G A K E hmargin decay τ hτ
  let Mphys := matrix G A K E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P)
  have hv' := vacuum_bandProjection β G A K E hmargin decay m hv
  have ho := bandProjection_exit β G.spacing_pos Y M hY (hw τ hτ) W.out
    (fun z => (W.exitWave z).congr (fun n => (visitExitAt_apply _ _ _ n z).symm)) v
  have hp := bandProjection_exit β G.spacing_pos Y Mphys hY
    (hw (physicalTransmission P) (physicalTransmission_bounds P)) W.outPhys
    (fun z => (W.exitWavePhys z).congr (fun n => (visitExitAt_apply _ _ _ n z).symm)) v
  rw [hv'] at ho hp
  intro w hw n
  have he : w = W.out v ∨ w = W.outPhys v := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hw
  rcases he with rfl | rfl
  · exact bandProjection_support β ho.symm n
  · exact bandProjection_support β hp.symm n

/-- Without any additional frequency hypothesis, both actual exits
lie in the true energy graph. The positive-bin floor gives a
relative error of one half at the exact rounded price. -/
theorem exits_trueGraph (m : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    let e := c.mass * PartnerWalk.levelPrice d m
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∃ z,
      Graph x.F.energy.operator w z ∧ ‖z - e • w‖ ≤ (e / 2) * ‖v‖ := by
  let W := data G A K E hmargin decay
  let p := PartnerWalk.levelPrice d m
  change ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), _
  intro w hw
  obtain ⟨z, hz, he⟩ := exits_trueGraph_of_bandFloor G A K E hmargin decay m hv
    G.spacing_pos (exits_positiveRoundedBands G A K E hmargin decay m hv) w hw
  refine ⟨z, hz, he.trans_eq ?_⟩
  change c.mass * (p / spacing s * (spacing s / 2)) * ‖v‖ = _
  field_simp [G.spacing_pos.ne']
  dsimp [p]
  ring

end StationaryExterior

end QG.Scalar.Microscopic
