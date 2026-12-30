import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerReachedBandSupport
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReachedWordFloor

/-! The lower frequency floor of the actual reached histories propagates
to both physical strong exits. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private reachedBand reachedBand_exit from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerReachedBandSupport
open private bandProjection vacuumSlot wordInBand bandProjection_support bodyBandProjection
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport
open private coordinateWords_inBand from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitActiveBands
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks
open private PartnerOutputIndex.slot PartnerOutputIndex.crossingOccupation
  PartnerOutputIndex.crossingCoefficients from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameCoordinates
open private chargedFrameAt levelChargedFrame ChargedFrame.Index ChargedFrame.coordinates
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts
open private vacIndex address_vacPrice levelPrice_strictMono chargedVacuum_target
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {H : Harmonics} {F : Barrier} {g : Gates F d}
  {P : PartnerPorts.Data x H F d D}

private theorem coordinates_level {m : ℕ} (i : PartnerOutputIndex P m) (hs : 0 < spacing s)
    (j : PartnerSlotIndex d D) (hj : j ∈ (i.coordinates hs).support) : j.1.1 = i.edge.level := by
  have hj' := Finsupp.mem_support_iff.mp hj
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · rw [PartnerOutputIndex.coordinates, ite_eq_left hc] at hj'
    cases ha : i.carried with
    | none => exact False.elim (hj' (by simp [ha]))
    | some a =>
      simp only [ha, PartnerOutputIndex.crossingCoefficients, Finsupp.finsetSum_apply] at hj'
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
      have he : PartnerOutputIndex.slot i hs (PartnerOutputIndex.crossingOccupation i w) = j := by
        by_contra hn
        exact hw (Finsupp.single_eq_of_ne (Ne.symm hn))
      subst j
      rfl
  · rw [PartnerOutputIndex.coordinates, ite_eq_right hc] at hj'
    rw [(Finsupp.single_apply_ne_zero.mp hj').1]
    rfl

private theorem reachedFrame_support (β : ℝ) (T : Set ℕ) (Y : Walk x H g)
    (hs : 0 < spacing s) (v₀ : Y.slot.rem.E) (hv₀ : vacuumSlot Y v₀ = x.F.o)
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w) (L : ∀ m, PartnerLevelGate P g m)
    (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    (hL : ∀ m ∈ T, ∀ i : (L m).Out,
      ((L m).output i).edge.level ∈ T ∧ wordInBand (s := s) β ((L m).output i).edge.word.val)
    (m : ℕ) (hm : m ∈ T) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    let p := PartnerWalk.levelPrice d m
    ∀ (i : B.Index p) j, j ∈ (B.coordinates p i).support →
      j.1.1 ∈ T ∧ wordInBand (s := s) β j.2.val := by
  let p := PartnerWalk.levelPrice d m
  change ∀ (i : ChargedFrame.Index (chargedFrameAt Y hs v₀ hv₀ hreal L p)) j,
    j ∈ (ChargedFrame.coordinates (chargedFrameAt Y hs v₀ hv₀ hreal L p) i).support → _
  have h : ∃ l, PartnerWalk.levelPrice d l = p := ⟨m, rfl⟩
  have Hm : h.choose = m := (levelPrice_strictMono d hs).injective h.choose_spec
  have hm' : h.choose ∈ T := by rwa [Hm]
  unfold chargedFrameAt
  rw [dite_eq_left h]
  rintro (i | i) j hj
  · have he : partnerLevelVacuum i = j :=
      (Finsupp.single_apply_ne_zero.mp (Finsupp.mem_support_iff.mp hj)).1.symm
    subst j
    exact ⟨hm', by simp [wordInBand, partnerLevelVacuum, PartnerWalk.vacuumWord]⟩
  · have ho := hL h.choose hm' i
    refine ⟨?_, coordinateWords_inBand β _ hs hβ ho.2 j hj⟩
    rw [coordinates_level _ hs j hj]
    exact ho.1

private theorem matrix_reachedVacuum (β : ℝ) (T : Set ℕ) (B : PartnerContactFrames d D)
    (hB : ∀ m ∈ T, let p := PartnerWalk.levelPrice d m
      ∀ i : B.Index p, ∀ j, j ∈ (B.coordinates p i).support →
        j.1.1 ∈ T ∧ wordInBand (s := s) β j.2.val)
    (j : PartnerBodyIndex d D) (hj : j.1 ∈ T) (i : PartnerSlotIndex d D)
    (hn : B.toBlocks.toMatrix.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) ≠ 0) :
    i.1.1 ∈ T ∧ wordInBand (s := s) β i.2.val := by
  by_cases he : i = vacIndex d D j
  · subst i
    exact ⟨hj, by simp [wordInBand, PartnerWalk.vacuumWord]⟩
  let C := B.toBlocks
  let a := partnerSlotAddress i
  let b := partnerSlotAddress (vacIndex d D j)
  have hab : a ≠ b := fun h => he (slotAddress_injective h)
  have hp : a.price = b.price := C.toMatrix.charge a b hn
  change C.entry a b ≠ 0 at hn
  rw [C.entry_at_price hp rfl] at hn
  have ha : a ∈ range (C.label b.price) := by
    by_contra ha
    exact hn (by rw [extendContact_outside_left _ _ ha, ite_eq_right hab])
  obtain ⟨k, hk⟩ := ha
  let _ := B.finite b.price
  change partnerSlotAddress k.val = partnerSlotAddress i at hk
  have e := slotAddress_injective hk
  subst i
  obtain ⟨n, _, hmem⟩ := Finset.mem_biUnion.mp k.property
  have hp' : b.price = PartnerWalk.levelPrice d j.1 := address_vacPrice d D j
  have hB' : ∀ i : B.Index b.price, ∀ i', i' ∈ (B.coordinates b.price i).support →
        i'.1.1 ∈ T ∧ wordInBand (s := s) β i'.2.val := by
    rw [hp']
    exact hB j.1 hj
  exact hB' n k.val hmem

namespace StationaryExterior

open private matrix propagation spectatorVacuum spectatorVacuum_read
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private initial_past_level from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalBudget
open private vacuum_bandProjection from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBandSupport
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- Only the outgoing words of vacuum columns on prescribed levels are
tested. Both original strong exits have this sharper frequency floor
on every shell of the full coherent initial span. -/
theorem exits_roundedBands_of_reachedWords {β : ℝ} (hβ : β ≤ PartnerPorts.bandScale s / P.C)
    (hR : 0 < s.2.1) (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hraw : ∀ l ∈ stationaryUsed d, ∀ ν : IdleLaw.Word,
      0 < transition (stationaryGates G A F) l ν → wordInBand (s := s) β ν)
    {m : ℕ} (hm : m ∈ stationaryUsed d) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n w k ≠ 0 → ∀ j, β ≤ IdleLaw.center s (frequency c (k j)) := by
  let W := data G A K E hmargin decay
  let Y := walk (x := x) (H := H) G A E decay
  let T := stationaryUsed d
  have hY : range (vacuumSlot Y) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_vacuum x H d G.spacing_pos
  have hv' := initial_past_level G A K E hmargin decay m hv
  have hV : v ∈ reachedBand β T := fun i =>
    ⟨congrArg (fun u : (partnerBodyHilbert x d D).E => u i)
        (vacuum_bandProjection β G A K E hmargin decay m hv),
      fun hi => hv'.2 i (fun he => hi (he.symm ▸ hm))⟩
  have hC (τ : ℕ → ℝ) (hτ : ∀ l, τ l ∈ Icc 0 1) :
      let M := matrix G A K E hmargin decay τ hτ
      ∀ j : PartnerBodyIndex d D, j.1 ∈ T → ∀ i : PartnerSlotIndex d D,
      M.entry (partnerSlotAddress i) (partnerSlotAddress (vacIndex d D j)) ≠ 0 →
      i.1.1 ∈ T ∧ wordInBand (s := s) β i.2.val := by
    let L := stationaryExteriorPartnerLevels G A K E hmargin τ hτ
    let B := partnerLevelContactFrames Y G.spacing_pos (spectatorVacuum G A E decay)
      (spectatorVacuum_read G A E decay) K.realPacket L
    apply matrix_reachedVacuum β T B
    apply reachedFrame_support β T Y G.spacing_pos _ _ K.realPacket L hβ
    intro l hl i
    let u := (L l).output i
    obtain ⟨j, hj⟩ := (L l).active i
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E
      (fun he => exteriorFallback_not_used he hl)] at hj
    have ht := stationaryTransition_of_coefficient j u.edge.row hj
    exact ⟨ht.2.symm ▸ stationaryUsed_step G.spacing_pos hR.le hsep hl ht.1,
      hraw l hl u.edge.word.val ht.1⟩
  let τ : ℕ → ℝ := fun _ => 1
  have hτ (l : ℕ) : τ l ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ho := reachedBand_exit β T G.spacing_pos Y
    (matrix G A K E hmargin decay τ hτ) (propagation G A K E hmargin decay τ hτ)
    hY (hC τ hτ) hv'.1 hV
    ((W.exitWave v).congr (fun n => (visitExitAt_apply _ _ _ n v).symm))
  have hp := reachedBand_exit β T G.spacing_pos Y
    (matrix G A K E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P))
    (propagation G A K E hmargin decay (physicalTransmission P) (physicalTransmission_bounds P))
    hY (hC (physicalTransmission P) (physicalTransmission_bounds P)) hv'.1 hV
    ((W.exitWavePhys v).congr (fun n => (visitExitAt_apply _ _ _ n v).symm))
  change ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), _
  intro w hw n
  have he : w = W.out v ∨ w = W.outPhys v := by simpa only [mem_insert_iff, mem_singleton_iff] using hw
  rcases he with rfl | rfl
  · exact bandProjection_support β ho n
  · exact bandProjection_support β hp n


/-- The common floor from the selected ordinary list, the fitted terminal
pair bank and the occupied partner band. With fixed positive band edges
and bounded terminal pair count per logarithm it has order inverse mass. -/
def reachedBandFloor (s : IdleLaw.Setting) (a x₀ K C : ℝ) : ℝ :=
  min (min (x₀ * a) (1 / 20) / (2 * s.2.1))
    (min ((9 / 50) / K) (PartnerPorts.bandScale s / C))

theorem reachedBandFloor_pos (hR : 0 < s.2.1) {a x₀ K C : ℝ}
    (ha : 0 < a) (hx : 0 < x₀) (hK : 0 < K) (hC : 0 < C) :
    0 < reachedBandFloor s a x₀ K C := by
  unfold reachedBandFloor PartnerPorts.bandScale r
  positivity

/-- The exact list and terminal-pair inequalities give the common
occupied band floor without an extra support premise. -/
theorem exits_reachedBandFloor {a x₀ V : ℝ} (hR : 0 < s.2.1)
    (hL : 10 * Real.pi ≤ length₂ s) (ht : 1 ≤ Real.log s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (ha : a ≤ d.low) (hx : 0 < x₀) (hx' : x₀ ≤ d.x₀)
    (hV : 1 + d.A * d.C ^ 2 / 2 ≤ V)
    {m : ℕ} (hm : m ∈ stationaryUsed d) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n w k ≠ 0 → ∀ j, reachedBandFloor s a x₀ V P.C ≤
        IdleLaw.center s (frequency c (k j)) := by
  let β := reachedBandFloor s a x₀ V P.C
  have hβ : β ≤ PartnerPorts.bandScale s / P.C :=
    (min_le_right _ _).trans (min_le_right _ _)
  apply exits_roundedBands_of_reachedWords G A K E hmargin decay hβ hR hsep _ hm hv
  intro l hl ν hν i hi
  have hne : ν ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨i,hi⟩
  rcases hl with hl | hl | hl | hl
  · exact False.elim (by have h := stationaryTransition_strict hν hne; omega)
  · exact (min_le_left _ _).trans
      (stationaryTransition_ordinary_floor hR hL ha hx hx' (Or.inl hl) hν hi)
  · exact (min_le_left _ _).trans
      (stationaryTransition_ordinary_floor hR hL ha hx hx' (Or.inr hl) hν hi)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (stationaryTerminal_canonical_floor G hV ht hl (stationaryTransition_terminal hl hν hne) hi)

/-- Applied true generator error on each exact outgoing image, at the
physical frequency edge of its reached stationary histories. -/
theorem exits_trueGraph_of_prescribedBands {a x₀ V : ℝ} (hR : 0 < s.2.1)
    (hL : 10 * Real.pi ≤ length₂ s) (ht : 1 ≤ Real.log s.2.1)
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (ha₀ : 0 < a) (ha : a ≤ d.low) (hx : 0 < x₀) (hx' : x₀ ≤ d.x₀)
    (hV : 1 + d.A * d.C ^ 2 / 2 ≤ V)
    {m : ℕ} (hm : m ∈ stationaryUsed d) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let W := data G A K E hmargin decay
    let p := PartnerWalk.levelPrice d m
    let β := reachedBandFloor s a x₀ V P.C
    ∀ w ∈ ({W.out v, W.outPhys v} : Set x.H.E), ∃ z,
      Graph x.F.energy.operator w z ∧
      ‖z - (c.mass * p : ℝ) • w‖ ≤ c.mass * (p / β * (spacing s / 2)) * ‖v‖ := by
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hV' : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hC : 0 < P.C := by linarith [P.large]
  exact exits_trueGraph_of_bandFloor G A K E hmargin decay m hv
    (reachedBandFloor_pos hR ha₀ hx hV' hC)
    (exits_reachedBandFloor G A K E hmargin decay hR hL ht hsep ha hx hx' hV hm hv)

end StationaryExterior

end QG.Scalar.Microscopic
