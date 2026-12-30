import QG.Scalar.Laboratory.Controls.LabFrameInsertion
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis
import QG.Scalar.Laboratory.Controls.LabFrameOccupation
import QG.Scalar.Laboratory.Controls.LabFramePlancherel

/-! Exact high-column synthesis at the disjoint laboratory dyads. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {j : ℕ}

/-- At a disjoint-band dyad, a supplied selected insertion with the exact split-sector
product is the high column of the literal forty-position packet. -/
theorem labels_packet_highColumn_of_splitHigh (D : Labels x j) (E : Envelopes) {v u : x.H.E}
    (hj : 2 ≤ j) (hSelected : D.U v = v)
    (hSector : ∀ m, ∀ᵐ p : Forty ∂volume,
      splitHigh x j (D.U v) p m =ᵐ[volume]
        (∏ i, packetAmp c E j i (p i) sc) • x.F.wave m u) :
    highColumn D (fun X => packet E j X • u) v := by
  apply labels_packet_highColumn D E hSelected (labels_momentum_packet_of_splitHigh D E hSector)
  intro z
  obtain ⟨hm, he⟩ := labels_atFrame_plancherel D z
  exact ⟨hm, he.trans (labels_momentum_sq_eq_selected D z hj)⟩

/-- Realize the original forty-packet position synthesis in the selected
Fock space on any low column satisfying the literal sector guards. -/
theorem labels_packet_highColumn_of_lowSupport (D : Labels x j) (E : Envelopes) (u : x.H.E)
    (hj : 2 ≤ j) (hAmp : ∀ i, Amplitude (packetAmp c E j i))
    (hPacket : ∀ i, ∀ p ∈ tsupport (packetAmp c E j i),
      |c.length * ‖p‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (hLow : ∀ m, PacketInsertionLowSupport c E j (x.F.wave m u)) :
    ∃ v : x.H.E, D.U v = v ∧ highColumn D (fun X => packet E j X • u) v := by
  obtain ⟨v, hSelected, hSector⟩ := exists_selectedPacketInsertion D E u hj hAmp hPacket hLow
  exact ⟨v, hSelected, labels_packet_highColumn_of_splitHigh D E hj hSelected hSector⟩

end QG.Scalar.Laboratory
