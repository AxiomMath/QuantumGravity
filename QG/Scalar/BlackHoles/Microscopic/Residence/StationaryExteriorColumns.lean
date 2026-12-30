import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled

/-! Exact physical columns for the installed stationary exterior contact. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

set_option maxHeartbeats 1000000

open private exterior_sizes exteriorFinite exteriorAddress ExteriorFinite.M ExteriorFinite.selected
  monoSlope from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride
open private exteriorPartnerLevel from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPartner
open private spectatorVacuum spectatorVacuum_read from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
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

theorem vacuum_action (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) (m : ℕ)
    (L : PartnerLevelGate P (stationaryGatesWithExterior (F := F) G A E) m)
    (hL : stationaryExteriorPartnerLevels G A B E hmargin τ hτ m = L)
    (i : PartnerLevelRows d D m) (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    let _ := L.finite
    (contact G A B E hmargin decay τ hτ).map
      (partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum i) v) =
      (∑ j : PartnerLevelRows d D m, L.gate (.inl j) (.inl i) •
        partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum j) v) +
      ∑ j : L.Out, L.gate (.inr j) (.inl i) •
        PartnerWalk.output (Y (x := x) (H := H) G A E decay) P (partnerBody x d D)
          m (L.output j).carried (L.output j).edge v := by
  subst L
  exact partnerLevelContact_vacuum_action (Y (x := x) (H := H) G A E decay) G.spacing_pos _
    (spectatorVacuum_read (x := x) (H := H) G A E decay) B.realPacket
    (stationaryExteriorPartnerLevels G A B E hmargin τ hτ) m i v

/-- The selected comparison column retains its exact vacuum entry and
its one normalized monopole append, on every physical spectator. -/
theorem selected_mono (τ : ℕ → ℝ) (hτ : ∀ m, τ m ∈ Set.Icc 0 1) {m : ℕ}
    (he : exteriorFallback d m) :
    PartnerWalk.disjointLines P (PartnerPorts.mono m) ∧
    ∃ j : Fin (dimension d m), ∃ z w : ℂ, w ≠ 0 ∧
      z = (Real.sqrt (1 - Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ) ∧
      w = (Real.sqrt (Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m)) : ℂ) ∧
      ∀ a v, (contact G A B E hmargin decay τ hτ).map
        (PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m j (some a)) v) =
        z • PartnerWalk.atAddress (Y (x := x) (H := H) G A E decay) (partnerBody x d D)
          (PartnerWalk.emptyAddress m j (some a)) v +
        w • partnerEmpty x d D
          (PartnerWalk.append (Y (x := x) (H := H) G A E decay) P a (PartnerPorts.mono m) v) := by
  have hs := exterior_sizes G E he
  have hm : threshold s < IdleLaw.mass s m := by
    have hp : 0 < threshold s := by unfold threshold r; positivity
    linarith only [he.2.2.2,hp]
  have hmass : 0 < IdleLaw.mass s m := mul_pos (Nat.cast_pos.mpr he.1) G.spacing_pos
  have hz := mul_pos hmass hmass
  let T := exteriorFinite (s := s) F G.spacing_pos hs.1 hs.2
  let j : Fin (dimension d m) := ⟨0,by omega⟩
  let L := exteriorPartnerLevel G A B E hmargin he
  let z : ℂ := Real.sqrt (1 - Γ F .scalar 0 (IdleLaw.mass s m * IdleLaw.mass s m))
  let w : ℂ := monoSlope (s := s) F m
  refine ⟨stationaryPartnerFallback_disjoint P G.total_pos B.lengthPositive B.partnerUpper hm,
    j,z,w,(norm_pos_iff.mp (partnerFallbackMonopoleSlope_norm F hz).1),rfl,rfl,?_⟩
  intro a v
  let b : {a : Option D.Index // PartnerWalk.legal s m a} := ⟨some a,hm⟩
  let i : PartnerLevelRows d D m := (j,b)
  let k : L.Out := ((.inl ()),b)
  let _ := L.finite
  have hL : stationaryExteriorPartnerLevels G A B E hmargin τ hτ m = L := by
    rw [stationaryExteriorPartnerLevels, dite_eq_left he]
  rw [partnerSlotColumn_address _ (PartnerWalk.emptyAddress m j (some a)) hm v]
  change (contact G A B E hmargin decay τ hτ).map
      (partnerSlotColumn _ (partnerLevelVacuum i) v) =
    z • partnerSlotColumn _ (partnerLevelVacuum i) v + _
  rw [vacuum_action G A B E hmargin decay τ hτ m L hL]
  have hV (r : PartnerLevelRows d D m) : L.gate (.inl r) (.inl i) = if r = i then z else 0 := by
    change stationaryLabeledContact _ (ExteriorFinite.M T) (.inl r.1,r.2) (.inl j,b) = _
    rw [stationaryLabeledContact_read]
    have h := ExteriorFinite.selected T (.inl r.1)
    change (ExteriorFinite.M T) (.inl r.1) (.inl j) = _ at h
    rw [h]
    have hval : r.1.val = 0 ↔ r.1 = j :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hie : r = i ↔ r.1 = j ∧ r.2 = b := Prod.ext_iff
    change (if r.2 = b then (if r.1.val = 0 then z else 0) else 0) = _
    simp only [hval, hie]
    by_cases h₁ : r.1 = j <;> by_cases h₂ : r.2 = b <;> simp [h₁, h₂]
  have hO (r : L.Out) : L.gate (.inr r) (.inl i) = if r = k then w else 0 := by
    obtain ⟨r,b'⟩ := r
    change stationaryLabeledContact _ (ExteriorFinite.M T) (.inr r,b') (.inl j,b) = _
    rw [stationaryLabeledContact_read]
    have h := ExteriorFinite.selected T (.inr r)
    change (ExteriorFinite.M T) (.inr r) (.inl j) = _ at h
    rw [h]
    rcases r with u | u
    · cases u
      have hk : (((.inl PUnit.unit,b') : L.Out) = k) ↔ b' = b :=
        ⟨fun h => congrArg Prod.snd h, fun h => congrArg _ h⟩
      by_cases hb : b' = b
      · exact (ite_eq_left hb).trans (ite_eq_left (hk.mpr hb)).symm
      · exact (ite_eq_right hb).trans (ite_eq_right (fun h => hb (hk.mp h))).symm
    · cases u
      have hk : ((.inr PUnit.unit,b') : L.Out) ≠ k := fun h => Sum.inr_ne_inl (congrArg Prod.fst h)
      exact (ite_self (0 : ℂ)).trans (ite_eq_right hk).symm
  simp_rw [hV,hO,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  change w • PartnerWalk.output _ P (partnerBody x d D) m (some a) _ v = _
  have hc : PartnerWalk.crossing s m (L.output k).edge.level := by
    change PartnerWalk.crossing s m 0
    exact ⟨hm, by simpa [IdleLaw.mass] using (show 0 ≤ threshold s by unfold threshold r; positivity)⟩
  simp only [PartnerWalk.output, ite_eq_left hc]
  change w • partnerBody x d D 0 _ none
    (PartnerWalk.append _ P a (PartnerPorts.mono m) v) = _
  exact congrArg (fun L : x.H.E →L[ℂ] (partnerBodyHilbert x d D).E =>
    w • L (PartnerWalk.append _ P a (PartnerPorts.mono m) v))
    (partnerBody_ground x d D (L.output k).edge.row)

open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)
open private levels_other from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerColumns
open private levels from QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerInstallation

private theorem exteriorLevels_other {m : ℕ} (hc : ¬ PartnerPorts.crosses s m) :
    stationaryExteriorPartnerLevels G A B E hmargin (physicalTransmission P) (physicalTransmission_bounds P) m =
      stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) m := by
  unfold stationaryExteriorPartnerLevels
  by_cases h : exteriorFallback d m
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]
    exact congrArg (fun L => L.transfer (stationaryGatesWithExterior_vacuum_unchanged G A E h))
      (levels_other G A B hc)

theorem vacuum_action_other {m : ℕ} (hc : ¬ PartnerPorts.crosses s m)
    (i : PartnerLevelRows d D m)
    (v : (Y (x := x) (H := H) G A E decay).slot.rem.E) :
    (transmitted G A B E hmargin decay).map
      (partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum i) v) =
    (comparison G A B E hmargin decay).map
      (partnerSlotColumn (Y (x := x) (H := H) G A E decay) (partnerLevelVacuum i) v) := by
  let L := stationaryExteriorPartnerLevels G A B E hmargin (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) m
  exact (vacuum_action G A B E hmargin decay _ _ m L (exteriorLevels_other G A B E hmargin hc) i v).trans
    (vacuum_action G A B E hmargin decay _ _ m L rfl i v).symm

/-- For a vacuum source outside the crossing interval, all legal
address coefficients agree, including nonempty target addresses. -/
theorem coefficient_other (source target : PartnerWalk.Address d D)
    (hs : PartnerWalk.legal s source.level source.partner)
    (ht : PartnerWalk.legal s target.level target.partner)
    (hv : source.word.val = 0) (hc : ¬ PartnerPorts.crosses s source.level) :
    (transmitted G A B E hmargin decay).coefficients target source =
      (comparison G A B E hmargin decay).coefficients target source := by
  let Y := Y (x := x) (H := H) G A E decay
  let v := spectatorVacuum (x := x) (H := H) G A E decay
  have hnorm : ⟪v,v⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map,
      spectatorVacuum_read (x := x) (H := H) G A E decay, QG.Boson.vacuum_unit]
  obtain ⟨⟨m,j,ν⟩,a⟩ := source
  have hν : ν = PartnerWalk.vacuumWord := Subtype.ext hv
  subst ν
  have h := vacuum_action_other G A B E hmargin decay hc (j,⟨a,hs⟩) v
  have hp := (transmitted G A B E hmargin decay).matrix target
    (PartnerWalk.emptyAddress m j a) ht hs v v
  have hb := (comparison G A B E hmargin decay).matrix target
    (PartnerWalk.emptyAddress m j a) ht hs v v
  have hsrc : PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) v =
      partnerSlotColumn Y (partnerLevelVacuum (j,⟨a,hs⟩)) v :=
    partnerSlotColumn_address Y (PartnerWalk.emptyAddress m j a) hs v
  rw [hsrc, h, hnorm, mul_one] at hp
  rw [hsrc, hnorm, mul_one] at hb
  exact hp.symm.trans hb

end QG.Scalar.Microscopic.StationaryExterior
