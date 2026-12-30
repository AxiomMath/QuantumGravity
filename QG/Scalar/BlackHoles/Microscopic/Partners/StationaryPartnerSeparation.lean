import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerGates
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

/-! The automatic separation margin both on reached levels and on
the explicit unused high-level fallback. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic

open private vacuum_valid from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D)
variable (G : StationaryContactData d) (A : Allocation d)

theorem stationaryPartnerFallback_disjoint (hR : 0 < s.2.1) (hL : 0 < length₂ s)
    (hupper : P.C * PartnerPorts.bandScale s + spacing s/2 ≤ threshold s)
    {m : ℕ} (hm : threshold s < IdleLaw.mass s m) :
    PartnerWalk.disjointLines P (PartnerPorts.mono m) := by
  intro i hi j hj
  have he : (monopole,m) = i := by
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi) (Finsupp.single_eq_of_ne' hn)
  rw [← he, stationaryPortBand_eq hR hL]
  exact Set.disjoint_left.mpr fun ω hω hP => by
    have htop := (P.bands j hj hP).2
    have hlo : IdleLaw.mass s m - spacing s/2 < ω := hω.1
    linarith only [hupper,hm,htop,hlo]

theorem stationaryPartnerCrossing_disjoint (hL : 0 < length₂ s) (hmargin : StationaryPortMargins d)
    (hlower : PartnerCode.cutoff s < PartnerPorts.bandScale s / P.C)
    (hupper : P.C * PartnerPorts.bandScale s + spacing s/2 ≤ threshold s)
    (m : ℕ) (j : Fin (dimension d m)) (a : IdleLaw.Address)
    (hc : PartnerWalk.crossing s m a.1) (hC : (stationaryGates G A F).C a (m,j.val,0) ≠ 0) :
    PartnerWalk.disjointLines P a.2.2 := by
  have hv : acceptable d m (m,j.val,0) := vacuum_valid d m j
  have ha := (stationaryGates G A F).charge _ _ hv _ hC
  by_cases hu : m ∈ stationaryUsed d
  · have hpos := (stationaryTransition_of_coefficient j ⟨a.2.1, ha.2.1⟩ hC).1
    intro i hi k hk
    have hlo := (stationaryUsed_ordinary_ports P G.total_pos hL hmargin hlower hu hpos hi).2.2
    have htop := stationaryPartnerBands_above_cutoff P hlower k hk
    exact Set.disjoint_left.mpr fun ω hω hP =>
      (show ω < PartnerCode.cutoff s from hlo hω).not_gt
        (show PartnerCode.cutoff s < ω from htop hP)
  · have hm : 0 < m := Nat.pos_of_ne_zero fun hm => hu (Or.inl hm)
    have ho : ¬ (main d m ∨ lowRange d m) := fun h =>
      hu (h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
    have hb : ¬ boundary d m := fun h => hu (Or.inr (Or.inr (Or.inr h)))
    have hne : a ≠ (m,j.val,0) := by
      intro h
      exact hc.1.not_ge (by simpa only [h] using hc.2)
    have hout : a ∈ Set.range (stationaryFallbackLabel (d := d) hm) := by
      by_contra h
      apply hC
      rw [stationaryFallback_completion G A F hm ho hb ha hv, extendContact_outside_left _ _ h,
        ite_eq_right hne]
    obtain ⟨k | k,rfl⟩ := hout
    · exact False.elim (hc.1.not_ge hc.2)
    · exact stationaryPartnerFallback_disjoint P G.total_pos hL hupper hc.1

end QG.Scalar.Microscopic
