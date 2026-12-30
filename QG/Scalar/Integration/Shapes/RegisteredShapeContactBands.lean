import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorData

/-! Each active output word of the original exterior-completed contact
occupies only bands separated from the partner frequencies. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private vacuum_valid BlockAt.label BlockAt.gate chosenBlock from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private index_ge_of_mem mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
open private exteriorBlocks actualExteriorBlocks exterior_sizes from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorOverride

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)

include B in
private theorem contact_disjoint_of_below {ν : IdleLaw.Word}
    (hBelow : ∀ i ∈ ν.support, PartnerPorts.portBand d i.2 ⊆ Set.Iio (PartnerCode.cutoff s)) :
    PartnerWalk.disjointLines P ν := by
  intro i hi l hl
  apply Set.disjoint_left.mpr
  intro ω hω hP
  exact (show ω < PartnerCode.cutoff s from hBelow i hi hω).not_gt
    (show PartnerCode.cutoff s < ω from stationaryPartnerBands_above_cutoff P B.partnerLower l hl hP)

private theorem exterior_active_address {m : ℕ} (hm : exteriorFallback d m)
    (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (hc : (stationaryGatesWithExterior (F := F) G A E).C e.address (m,j.val,0) ≠ 0) :
    e.address ∈ Set.range (BlockAt.label (actualExteriorBlocks (F := F) G E m hm)) := by
  have hv : acceptable d m (m,j.val,0) := vacuum_valid d m j
  have he := (stationaryGatesWithExterior (F := F) G A E).charge m _ hv _ hc
  by_contra hn
  apply hc
  change (exteriorBlocks (F := F) G A (actualExteriorBlocks (F := F) G E)).C
    e.address (m,j.val,0) = 0
  rw [GateBlocks.C_at_charge _ he hv]
  change extendContact
    (BlockAt.label (if h : exteriorFallback d m then actualExteriorBlocks (F := F) G E m h
      else chosenBlock G A F m))
    (BlockAt.gate (if h : exteriorFallback d m then actualExteriorBlocks (F := F) G E m h
      else chosenBlock G A F m)) e.address (m,j.val,0) = 0
  rw [dite_eq_left hm, extendContact_outside_left _ _ hn, ite_eq_right]
  exact fun h => hn ⟨.inl j, h.symm⟩

include B hmargin in
/-- Every active vacuum-column output is disjoint from the physical partner
bands, including noncrossing rows and both exterior fallback words. -/
theorem stationaryExterior_active_disjointLines
    (m : ℕ) (j : Fin (dimension d m)) (e : PartnerWalk.Edge d)
    (hc : (stationaryGatesWithExterior (F := F) G A E).C e.address (m,j.val,0) ≠ 0) :
    PartnerWalk.disjointLines P e.word.val := by
  by_cases hu : m ∈ stationaryUsed d
  · have hc' : (stationaryGates G A F).C e.address (m,j.val,0) ≠ 0 := by
      rwa [stationaryGatesWithExterior_vacuum_unchanged G A E
        (fun he => exteriorFallback_not_used he hu)] at hc
    have hpos := (stationaryTransition_of_coefficient j e.row hc').1
    exact contact_disjoint_of_below B fun i hi =>
      (stationaryUsed_port_below_cutoff G.total_pos B.lengthPositive B.ordinaryPorts hu hpos hi).2
  · by_cases hm : mass s m ≤ threshold s
    · have ht : 0 ≤ threshold s := by unfold threshold r; positivity
      have htop : mass s m ≤ 2 * s.2.1 := by linarith only [hm, ht, B.crossingHigh]
      have hsmall : mass s m ≤ d.C * Real.sqrt (length₂ s) := by
        by_contra! h
        by_cases hmain : d.x₀ * s.2.1 ≤ mass s m
        · exact hu (Or.inr (Or.inl ⟨hmain, htop⟩))
        · exact hu (Or.inr (Or.inr (Or.inl ⟨h, lt_of_not_ge hmain⟩)))
      have hv : acceptable d m (m,j.val,0) := vacuum_valid d m j
      have he := ((stationaryGatesWithExterior (F := F) G A E).charge m _ hv _ hc).1
      change e.level + index e.word.val = m at he
      apply contact_disjoint_of_below B
      intro i hi
      have hi' : i.2 ≤ m := (index_ge_of_mem hi).trans (by omega)
      have hm' := (mass_mono G.spacing_pos.le hi').trans hsmall
      rw [stationaryPortBand_eq G.total_pos B.lengthPositive]
      exact fun ω hω => hω.2.trans_le
        ((add_le_add hm' le_rfl).trans B.ordinaryPorts.terminal)
    · have hm' := lt_of_not_ge hm
      have hx := exteriorFallback_of_unused B hm' hu
      obtain ⟨k, hk⟩ := exterior_active_address G A E hx j e hc
      change PartnerWalk.disjointLines P e.address.2.2
      rw [← hk]
      rcases k with k | k | k
      · simp [PartnerWalk.disjointLines, show
          (BlockAt.label (actualExteriorBlocks (F := F) G E m hx) (.inl k)).2.2 = 0 from rfl]
      · exact stationaryPartnerFallback_disjoint P G.total_pos B.lengthPositive B.partnerUpper hm'
      · exact partnerFallbackWord_disjoint P G.total_pos B.lengthPositive hmargin hm'

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
