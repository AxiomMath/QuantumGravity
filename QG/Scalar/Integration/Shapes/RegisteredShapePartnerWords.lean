import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
import QG.Canonical.BlackHoles.PartnerSplit
import QG.Boson.Actions

/-! The vacuum spectator determines the partner action on every disjoint
word, both before and after the physical packet is appended. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Scalar.Microscopic
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Boson QG.Recognition
open private visit_coeff_eq from QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates
open private slotWord_overlap from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
    {Y : Walk x H g} {P : PartnerPorts.Data x H F d D}
    {V : Unitary x.H x.H} {M : D.Index → D.Index → ℂ}

private theorem overlap_fixed {ν : PartnerWalk.Occupation}
    (ha : PartnerWalk.disjointLines P ν.val) {a b : Amp}
    (hoff : ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k) :
    PartnerPorts.wordOverlap c H d 0 ν.val b = PartnerPorts.wordOverlap c H d 0 ν.val a := by
  unfold PartnerPorts.wordOverlap Finsupp.prod
  apply Finset.prod_congr rfl
  intro i hi
  have hw : pairAmp (wave c H d i 0) b = pairAmp (wave c H d i 0) a := by
    apply visit_coeff_eq H
    intro k hk
    apply hoff
    intro h
    obtain ⟨l, hl, hmem⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (ha i hi l hl) hk hmem
  simp only [hw]

private theorem partner_coherent_ext {u v : x.H.E}
    (h : ∀ a, Amplitude a → ⟪V (x.F.expVec a), u⟫_ℂ = ⟪V (x.F.expVec a), v⟫_ℂ) :
    u = v := by
  have ht : Total (fun a : ValidAmp => x.F.expVec a) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply V.symm.injective
  apply eqByTotal ht
  rintro ⟨a, ha⟩
  rw [← V.inner_map_map, ← V.inner_map_map (x.F.expVec a) (V.symm v),
    V.apply_symm_apply, V.apply_symm_apply]
  exact h a ha

/-- At every ordinary word, the partner action just moves the same
spectator. At a crossing it also changes the actual appended packet. -/
theorem partner_words
    (coherent : ∀ a, Amplitude a → ∃ b, Amplitude b ∧ V (x.F.expVec a) = x.F.expVec b ∧
      ∀ k, frequency c k ∉ PartnerSplit.partnerBand P → b k = a k)
    (packet : ∀ i, V (P.packet 0 i) = ∑ l, M l i • P.packet 0 l)
    {v w : Y.slot.rem.E}
    (move : V (Y.slot.V PartnerWalk.vacuumWord v) = Y.slot.V PartnerWalk.vacuumWord w)
    (ν : PartnerWalk.Occupation) (ha : PartnerWalk.disjointLines P ν.val) :
    V (Y.slot.V ν v) = Y.slot.V ν w ∧
    ∀ i, V (PartnerWalk.append Y P i ν.val v) =
      ∑ l, M l i • PartnerWalk.append Y P l ν.val w := by
  have slot : V (Y.slot.V ν v) = Y.slot.V ν w := by
    apply partner_coherent_ext (V := V)
    intro a h
    obtain ⟨b, hb, he, hoff⟩ := coherent a h
    rw [V.inner_map_map, he, slotWord_overlap Y ν v a h, slotWord_overlap Y ν w b hb,
      overlap_fixed ha hoff, ← move, ← he, V.inner_map_map]
  refine ⟨slot, fun i => ?_⟩
  apply partner_coherent_ext (V := V)
  intro a h
  obtain ⟨b, hb, he, _⟩ := coherent a h
  have hpacket := V.inner_map_map (x.F.expVec a) (P.packet 0 i)
  rw [he, packet, inner_sum] at hpacket
  rw [V.inner_map_map, he, partnerAppend_normalized Y P i ν ha v a h, ← hpacket,
    inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_smul_right, inner_smul_right, partnerAppend_normalized Y P l ν ha w b hb,
    ← slot, ← he, V.inner_map_map, mul_left_comm]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
