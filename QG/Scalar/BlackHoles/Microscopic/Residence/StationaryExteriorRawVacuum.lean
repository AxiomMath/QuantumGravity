import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorColumns
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRawVacuumColumn

/-! Identify the comparison contact with the raw stationary gate on
every vacuum column in the reached and low sectors. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private rawEdgeEmbedding edgeAddress_injective output_emptyEdge from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRawVacuumColumn
open private vacuum_valid ordinary_pos boundary_pos terminalWord_positive word_ne_zero_of_index fallback_valid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private dimension_zero boundary_not_low from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private ordinaryOutAddress terminalOutAddress fallbackOutAddress
  from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerContact
open private partnerSlotColumn_address from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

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
private theorem oneTransmission (_ : ℕ) : (1 : ℝ) ∈ Set.Icc 0 1 := by simp

private abbrev raw := stationaryGatesWithExterior (F := F) G A E

private theorem active_address_range {m : ℕ} {κ : Type}
    (label : Fin (dimension d m) ⊕ κ ↪ IdleLaw.Address)
    (M : Matrix (Fin (dimension d m) ⊕ κ) (Fin (dimension d m) ⊕ κ) ℂ)
    (row : Fin (dimension d m)) (b : IdleLaw.Address)
    (hrow : label (.inl row) = (m,row.val,0))
    (hread : (stationaryGates G A F).C b (m,row.val,0) =
      extendContact label M b (m,row.val,0))
    (hactive : (stationaryGates G A F).C b (m,row.val,0) ≠ 0) :
    b ∈ Set.range label := by
  by_contra h
  apply hactive
  rw [hread, extendContact_outside_left _ _ h, ite_eq_right]
  exact fun e => h ⟨.inl row, hrow.trans e.symm⟩

private theorem ordinaryRaw_support {m : ℕ}
    (ho : main d m ∨ lowRange d m) (row : Fin (dimension d m))
    (e : PartnerWalk.Edge d)
    (he : (stationaryGates G A F).C e.address (m,row.val,0) ≠ 0) :
    e.address ∈ Set.range (stationaryOrdinaryReducedLabel G A F m) := by
  have hv := vacuum_valid d m row
  have hb := (stationaryGates G A F).charge m _ hv _ he
  obtain ⟨k,hk⟩ := active_address_range G A (stationaryOrdinaryLabel A m) _ row e.address
    (stationaryOrdinaryLabel_vacuum A row) (stationaryOrdinary_completion G A F ho hb hv) he
  cases k with
  | inl k => exact ⟨.inl k,hk⟩
  | inr k =>
      have ha : (stationaryGates G A F).C k.val (m,row.val,0) ≠ 0 := by
        change (stationaryGates G A F).C (stationaryOrdinaryLabel A m (.inr k)) (m,row.val,0) ≠ 0
        exact hk ▸ he
      exact ⟨.inr ⟨k, row, ha⟩, hk⟩

private theorem raw_column_of_level {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (address : κ ↪ IdleLaw.Address) (valid : ∀ j, acceptable d m (address j))
    (separated : ∀ k, PartnerWalk.crossing s m (address k).1 → PartnerWalk.disjointLines P (address k).2.2)
    (M : Matrix (Fin (dimension d m) ⊕ κ) (Fin (dimension d m) ⊕ κ) ℂ)
    (hU : M ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ κ) ℂ) (hS : Mᵀ = M)
    (hnon : ∀ k, (address k).2.2 ≠ 0)
    (hactive : ∀ k, ∃ j : Fin (dimension d m), (raw (F := F) G A E).C (address k) (m,j.val,0) ≠ 0)
    (hlevel : stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1)
      oneTransmission m =
      partnerGateOfAddress P address valid separated M hU hS hnon hactive)
    (row : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E)
    (hread : ∀ k : Fin (dimension d m) ⊕ κ,
      M k (.inl row) = (raw (F := F) G A E).C ((rawEdgeEmbedding address valid hnon k).address) (m,row.val,0))
    (hsupport : ∀ e : PartnerWalk.Edge d, (raw (F := F) G A E).C e.address (m,row.val,0) ≠ 0 →
      e.address ∈ Set.range (fun k => ((rawEdgeEmbedding address valid hnon k).address))) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (m,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) m a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m row a) v)) := by
  let L := partnerGateOfAddress P address valid separated M hU hS hnon hactive
  rw [partnerSlotColumn_address _ _ ha]
  change HasSum _ ((contact G A B E hmargin decay (fun _ => 1) oneTransmission).map
    (partnerSlotColumn _ (partnerLevelVacuum (row,⟨a,ha⟩)) v))
  rw [vacuum_action G A B E hmargin decay _ _ m L hlevel]
  apply partnerGateOfAddress_raw_vacuum_sum P address valid hnon separated M hU hS hactive _ row a ha v hread
  intro e h
  obtain ⟨k,hk⟩ := hsupport e h
  exact ⟨k, edgeAddress_injective hk⟩

private theorem ordinaryVacuumSum {m : ℕ}
    (hm : ¬exteriorFallback d m) (ho : main d m ∨ lowRange d m)
    (row : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (m,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) m a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m row a) v)) := by
  let e := ordinaryOutAddress G A (F := F) m
  let ho' (k : StationaryActiveOutgoing G A F m) : acceptable d m (e k) := k.val.property.1
  let hnon (k : StationaryActiveOutgoing G A F m) : (e k).2.2 ≠ 0 := k.val.property.2.1
  let sep (k : StationaryActiveOutgoing G A F m) (hc : PartnerWalk.crossing s m (e k).1) :
      PartnerWalk.disjointLines P (e k).2.2 :=
    let ⟨j,hj⟩ := stationaryActiveOutgoing_read G A F k
    stationaryPartnerCrossing_disjoint P G A B.lengthPositive B.ordinaryPorts
      B.partnerLower B.partnerUpper m j (e k) hc hj
  let M := stationaryThinnedOrdinaryReduced G A F m 1
  let hu := stationaryThinnedOrdinaryReduced_unitary G A F ho (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  let hactive (k : StationaryActiveOutgoing G A F m) :
      ∃ j : Fin (dimension d m), (raw (F := F) G A E).C (e k) (m,j.val,0) ≠ 0 := by
    obtain ⟨j,hj⟩ := stationaryActiveOutgoing_read G A F k
    exact ⟨j, by rw [stationaryGatesWithExterior_vacuum_unchanged G A E hm]; exact hj⟩
  refine raw_column_of_level G A B E hmargin decay e ho' sep M hu.1 hu.2 hnon hactive ?_ row a ha v ?_ ?_
  · unfold stationaryExteriorPartnerLevels
    rw [dite_eq_right hm, stationaryPartnerLevels_ordinary P G A _ (fun _ => 1) oneTransmission ho]
    rfl
  · intro k
    change stationaryThinnedOrdinaryReduced G A F m 1 k (.inl row) = _
    rw [stationaryThinnedOrdinaryReduced_one, stationaryOrdinaryReduced_read G A F ho,
      stationaryGatesWithExterior_vacuum_unchanged G A E hm]
    cases k <;> rfl
  · intro z hz
    have h : (stationaryGates G A F).C z.address (m,row.val,0) ≠ 0 := by
      rw [← stationaryGatesWithExterior_vacuum_unchanged G A E hm]
      exact hz
    obtain ⟨k,hk⟩ := ordinaryRaw_support G A ho row z h
    refine ⟨k,?_⟩
    cases k <;> exact hk

private theorem terminalVacuumSum {m : ℕ} (hm : ¬exteriorFallback d m) (hb : boundary d m)
    (row : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (m,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) m a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m row a) v)) := by
  let e := terminalOutAddress G hb
  let M := terminalContact (fun k => allTrigger F m (stationaryTerminalWords G hb k).val s)
  have hgate : stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1)
      oneTransmission m =
      (stationaryPartnerTerminalLevel P G A (stationaryPartnerCrossing_disjoint P G A
        B.lengthPositive B.ordinaryPorts B.partnerLower B.partnerUpper) hb).transfer
        (stationaryGatesWithExterior_vacuum_unchanged G A E hm) := by
    unfold stationaryExteriorPartnerLevels
    rw [dite_eq_right hm]
    unfold stationaryPartnerLevels
    rw [dite_eq_right (show ¬(main d m ∨ lowRange d m) from
        fun h => h.elim (G.terminal_separate m hb) (boundary_not_low hb)), dite_eq_left hb]
  let valid (k : Fin (dimension d m)) : acceptable d m (e k) := by
    change acceptable d m (0,0,(stationaryTerminalWords G hb k).val)
    exact ⟨by simpa using (stationaryTerminalWords G hb k).property.1,
      by simp [dimension_zero], terminalWord_positive d (stationaryTerminalWords G hb k).property⟩
  let sep (k : Fin (dimension d m)) (hc : PartnerWalk.crossing s m (e k).1) :=
    stationaryPartnerCrossing_disjoint P G A B.lengthPositive B.ordinaryPorts B.partnerLower
      B.partnerUpper m k _ hc (stationaryTerminal_outgoing_active G A F hb k)
  let hu := terminalContact_unitary _ (stationaryTerminal_trigger G F hb)
  let hnon (k : Fin (dimension d m)) : (e k).2.2 ≠ 0 :=
    word_ne_zero_of_index (boundary_pos G hb) (stationaryTerminalWords G hb k).property.1
  have hact (k : Fin (dimension d m)) : ∃ j : Fin (dimension d m),
      (raw (F := F) G A E).C (e k) (m,j.val,0) ≠ 0 := by
    refine ⟨k,?_⟩
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E hm]
    exact stationaryTerminal_outgoing_active G A F hb k
  refine raw_column_of_level G A B E hmargin decay e valid sep M hu.1 hu.2 hnon hact ?_ row a ha v ?_ ?_
  · exact hgate
  · intro k
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E hm]
    have hr := (stationaryTerminal_read G A F hb k (.inl row)).symm
    rw [stationaryTerminalLabel_vacuum] at hr
    cases k <;> exact hr
  · intro z hz
    have ho : (stationaryGates G A F).C z.address (m,row.val,0) ≠ 0 := by
      rw [← stationaryGatesWithExterior_vacuum_unchanged G A E hm]
      exact hz
    have hv := vacuum_valid d m row
    have hzv := (stationaryGates G A F).charge m _ hv _ ho
    obtain ⟨k,hk⟩ := active_address_range G A (stationaryTerminalLabel G hb) _ row z.address
      (stationaryTerminalLabel_vacuum G hb row) (stationaryTerminal_completion G A F hb hzv hv) ho
    exact ⟨k, by cases k <;> exact hk⟩

private theorem fallbackVacuumSum {m : ℕ} (hm : 0 < m) (he : ¬exteriorFallback d m)
    (ho : ¬ (main d m ∨ lowRange d m)) (hb : ¬ boundary d m)
    (row : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (m,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) m a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m row a) v)) := by
  let e := fallbackOutAddress (d := d) hm
  let M := stationaryFallbackContact G F m
  have hgate : stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1)
      oneTransmission m =
      (stationaryPartnerFallbackLevel P G A (stationaryPartnerCrossing_disjoint P G A
        B.lengthPositive B.ordinaryPorts B.partnerLower B.partnerUpper) hm ho hb).transfer
        (stationaryGatesWithExterior_vacuum_unchanged G A E he) := by
    unfold stationaryExteriorPartnerLevels
    rw [dite_eq_right he]
    unfold stationaryPartnerLevels
    rw [dite_eq_right ho, dite_eq_right hb, dite_eq_left hm]
  let valid (_ : Unit) : acceptable d m (e ()) := fallback_valid d hm
  let hnon (k : Unit) : (e k).2.2 ≠ 0 :=
    word_ne_zero_of_index hm (by cases k; simp [e, fallbackOutAddress, index])
  have hact (k : Unit) : ∃ j : Fin (dimension d m),
      (raw (F := F) G A E).C (e k) (m,j.val,0) ≠ 0 := by
    cases k
    obtain ⟨j,hj⟩ := stationaryFallback_outgoing_active G A F hm ho hb
    refine ⟨j,?_⟩
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E he]
    exact hj
  let sep (k : Unit) (hc : PartnerWalk.crossing s m (e k).1) :=
    let ⟨j,hj⟩ := hact k
    stationaryPartnerCrossing_disjoint P G A B.lengthPositive B.ordinaryPorts B.partnerLower
      B.partnerUpper m j _ hc ((stationaryGatesWithExterior_vacuum_unchanged G A E he j _) ▸ hj)
  let hu := stationaryFallback_unitary G F hm
  refine raw_column_of_level G A B E hmargin decay e (fun k => by cases k; exact valid ())
    sep M hu.1 hu.2 hnon hact ?_ row a ha v ?_ ?_
  · exact hgate
  · intro k
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E he]
    have hr := (stationaryFallback_read G A F hm ho hb k (.inl row)).symm
    rw [stationaryFallbackLabel_vacuum] at hr
    cases k <;> exact hr
  · intro z hz
    have h : (stationaryGates G A F).C z.address (m,row.val,0) ≠ 0 := by
      rw [← stationaryGatesWithExterior_vacuum_unchanged G A E he]
      exact hz
    have hv := vacuum_valid d m row
    have hzv := (stationaryGates G A F).charge m _ hv _ h
    obtain ⟨k,hk⟩ := active_address_range G A (stationaryFallbackLabel (d := d) hm) _ row z.address
      (stationaryFallbackLabel_vacuum hm row) (stationaryFallback_completion G A F hm ho hb hzv hv) h
    exact ⟨k, by cases k <;> exact hk⟩

private theorem groundVacuumSum (row : Fin (dimension d 0)) (a : Option D.Index)
    (ha : PartnerWalk.legal s 0 a) (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (0,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) 0 a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress 0 row a) v)) := by
  let i : PartnerLevelRows d D 0 := (row,⟨a,ha⟩)
  have he : ¬exteriorFallback d 0 := fun h => h.1.false
  have ho : ¬ (main d 0 ∨ lowRange d 0) := fun h => (ordinary_pos G h).false
  have hb : ¬ boundary d 0 := fun h => (boundary_pos G h).false
  let L := (stationaryPartnerGroundLevel P G A).transfer
    (stationaryGatesWithExterior_vacuum_unchanged G A E he)
  have hL : stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1)
      oneTransmission 0 = L := by
    unfold L
    unfold stationaryExteriorPartnerLevels
    rw [dite_eq_right he]
    unfold stationaryPartnerLevels
    rw [dite_eq_right ho, dite_eq_right hb, dite_eq_right (Nat.lt_irrefl 0)]
  have hcol := vacuum_action G A B E hmargin decay _ _ 0 L hL i v
  change (comparison G A B E hmargin decay).map (partnerSlotColumn _ (partnerLevelVacuum i) v) =
    _ at hcol
  have hcol' : (comparison G A B E hmargin decay).map (partnerSlotColumn _ (partnerLevelVacuum i) v) =
      partnerSlotColumn _ (partnerLevelVacuum i) v := by
    rw [hcol]
    change (∑ k : PartnerLevelRows d D 0, (1 : Matrix (PartnerLevelRows d D 0 ⊕ Fin 0)
      (PartnerLevelRows d D 0 ⊕ Fin 0) ℂ) (.inl k) (.inl i) •
      partnerSlotColumn _ (partnerLevelVacuum k) v) + (∑ _k : Fin 0, _) = _
    simp [Matrix.one_apply]
  rw [partnerSlotColumn_address _ _ ha]
  change HasSum _ ((comparison G A B E hmargin decay).map
    (partnerSlotColumn _ (partnerLevelVacuum i) v))
  rw [hcol']
  let z : PartnerWalk.Edge d := ⟨0,row,PartnerWalk.vacuumWord⟩
  have hsrc : z.address = (0,row.val,0) := rfl
  have hv : acceptable d 0 (0,row.val,0) := vacuum_valid d 0 row
  have hcoef : ∀ e : PartnerWalk.Edge d, (raw (F := F) G A E).C e.address (0,row.val,0) =
      if e = z then 1 else 0 := by
    intro e
    rw [stationaryGatesWithExterior_vacuum_unchanged G A E he]
    by_cases heq : e = z
    · subst e
      simpa only [hsrc, ite_true] using stationaryGround_read G A F hv hv
    · rw [ite_eq_right heq]
      by_contra h
      have hacc := (stationaryGates G A F).charge 0 _ hv _ h
      rw [stationaryGround_read G A F hacc hv, ite_eq_right] at h
      · exact h rfl
      · exact fun hz => heq (edgeAddress_injective (hz.trans hsrc.symm))
  have hzout : PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) 0 a z v =
      partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum i) v :=
    (output_emptyEdge P _ a row v).trans (partnerSlotColumn_address _ _ ha v)
  convert hasSum_ite_eq z (partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum i) v)
    using 1
  funext e
  by_cases h : e = z
  · rw [h, hcoef, ite_eq_left rfl, ite_eq_left rfl, one_smul, hzout]
  · rw [hcoef, ite_eq_right h, ite_eq_right h, zero_smul]

/-- On every used or low-energy level the comparison contact is
the strong raw vacuum sum on all ordinary outgoing addresses. -/
theorem vacuumColumn {m : ℕ} (hm : m ∈ stationaryUsed d ∨ mass s m ≤ threshold s)
    (row : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    HasSum (fun e : PartnerWalk.Edge d => (raw (F := F) G A E).C e.address (m,row.val,0) •
      PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D) m a e v)
      ((comparison G A B E hmargin decay).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m row a) v)) := by
  have hnot : ¬ exteriorFallback d m := by
    intro he
    rcases hm with hu | hlo
    · exact exteriorFallback_not_used he hu
    · have ht : 0 ≤ threshold s := by unfold threshold r; positivity
      linarith only [he.2.2.2, hlo, ht]
  by_cases ho : main d m ∨ lowRange d m
  · exact ordinaryVacuumSum G A B E hmargin decay hnot ho row a ha v
  by_cases hb : boundary d m
  · exact terminalVacuumSum G A B E hmargin decay hnot hb row a ha v
  obtain rfl | hm := m.eq_zero_or_pos
  · exact groundVacuumSum G A B E hmargin decay row a ha v
  · exact fallbackVacuumSum G A B E hmargin decay hm hnot ho hb row a ha v

end QG.Scalar.Microscopic.StationaryExterior
