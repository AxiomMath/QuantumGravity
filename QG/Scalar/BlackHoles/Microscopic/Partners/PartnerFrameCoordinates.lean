import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBlockEmbedding

/-! The finite address coefficients of a physical outgoing frame. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private partnerCoefficients partnerCoefficients_support partnerAppend_combination
  partner_address_positive from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private PartnerOutputIndex.body PartnerOutputIndex.field_crossing
  PartnerOutputIndex.field_noncrossing from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) {P : PartnerPorts.Data x H F d D}
variable {m : ℕ} (i : PartnerOutputIndex P m)

namespace PartnerOutputIndex

private def slot (hs : 0 < spacing s) (w : PartnerWalk.Occupation) :
    PartnerSlotIndex d D := (PartnerOutputIndex.body i hs, w)

private def crossingOccupation {a : D.Index}
    (w : (partnerCoefficients P a).support) : PartnerWalk.Occupation :=
  ⟨i.edge.word.val + w.val,
    partner_address_positive P i.edge.word (partnerCoefficients_support P a w.property)⟩

private def crossingCoefficients (hs : 0 < spacing s) (a : D.Index) :
    PartnerSlotIndex d D →₀ ℂ :=
  ∑ w ∈ (partnerCoefficients P a).support.attach,
    Finsupp.single (i.slot hs (i.crossingOccupation w)) (partnerCoefficients P a w.val)

/-- The physical outgoing column in the original spectator coordinates. -/
def coordinates (hs : 0 < spacing s) : PartnerSlotIndex d D →₀ ℂ :=
  if PartnerWalk.crossing s m i.edge.level then
    match i.carried with
    | some a => i.crossingCoefficients hs a
    | none => 0
  else Finsupp.single (i.slot hs i.edge.word) 1

private theorem crossing_summation (hs : 0 < spacing s) (a : D.Index) (v : Y.slot.rem.E) :
    Finsupp.linearCombination ℂ (fun j => partnerSlotColumn Y j v)
      (i.crossingCoefficients hs a) =
    (partnerBodyColumn x d D (PartnerOutputIndex.body i hs)) (PartnerWalk.append Y P a i.edge.word.val v) := by
  rw [crossingCoefficients, map_sum]
  simp only [Finsupp.linearCombination_single]
  rw [partnerAppend_combination, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro w _
  have hp : ∀ b ∈ (i.edge.word.val + w.val).support, 0 < b.2 :=
    (i.crossingOccupation w).property
  simp only [slot, partnerSlotColumn, PartnerWalk.slotWord, dite_eq_left hp]
  rfl

theorem coordinates_column (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
    (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o) (v : Y.slot.rem.E) :
    Finsupp.linearCombination ℂ (fun j => partnerSlotColumn Y j v) (i.coordinates hs) =
      i.column Y hs v₀ hv₀ v := by
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · cases ha : i.carried with
    | none =>
      have hl := i.legal
      rw [ha] at hl
      exact False.elim ((not_le.mpr hc.1) hl)
    | some a =>
      rw [coordinates, ite_eq_left hc, ha]
      rw [crossing_summation Y i hs a v]
      rw [column, PartnerOutputIndex.field_crossing Y i v₀ hv₀ hc a ha]
      rfl
  · rw [coordinates, ite_eq_right hc, Finsupp.linearCombination_single, one_smul,
      column, PartnerOutputIndex.field_noncrossing Y i v₀ hv₀ hc]
    rfl

private theorem packetCoefficients_real
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w) (a : D.Index) (w : IdleLaw.Word) :
    conj (partnerCoefficients P a w) = partnerCoefficients P a w := by
  unfold partnerCoefficients Finsupp.sum
  rw [Finsupp.finsetSum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : a.2.1 = true
  · simp only [ite_eq_left h, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal, hreal, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    by_cases he : P.layout.encode a.2 u σ = w <;> simp [he]
  · by_cases he : P.layout.encode a.2 u 1 = w <;>
      simp [h, he, hreal]

theorem coordinates_real (hs : 0 < spacing s)
    (hreal : ∀ a w, conj (P.angle a w) = P.angle a w) (j : PartnerSlotIndex d D) :
    conj (i.coordinates hs j) = i.coordinates hs j := by
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · rw [coordinates, ite_eq_left hc]
    cases i.carried with
    | none => simp
    | some a =>
      simp only [crossingCoefficients, Finsupp.finsetSum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : i.slot hs (i.crossingOccupation w) = j <;>
        simp [h, packetCoefficients_real hreal]
  · by_cases h : i.slot hs i.edge.word = j <;>
      simp [coordinates, hc, h]

private theorem word_add_index (ν p : IdleLaw.Word) :
    IdleLaw.mass s (index (ν + p)) = IdleLaw.mass s (index ν) + IdleLaw.mass s (index p) := by
  rw [index_add]
  simp [IdleLaw.mass, add_mul]

theorem coordinates_charge (hs : 0 < spacing s) (l : Fin (dimension d m))
    (hG : g.C i.edge.address (m,l.val,0) ≠ 0) (j : PartnerSlotIndex d D)
    (hj : i.coordinates hs j ≠ 0) :
    (partnerSlotAddress j).price = PartnerWalk.levelPrice d m := by
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · rw [coordinates, ite_eq_left hc] at hj
    cases ha : i.carried with
    | none => exact False.elim (hj (by simp [ha]))
    | some a =>
      simp only [ha, crossingCoefficients, Finsupp.finsetSum_apply] at hj
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      have h : i.slot hs (i.crossingOccupation w) = j := by
        by_contra! hn
        exact hw (Finsupp.single_eq_of_ne (Ne.symm hn))
      subst j
      exact partnerCrossing_charge P l i.edge hc hG _
        (partnerCoefficients_support P a w.property)
  · rw [coordinates, ite_eq_right hc] at hj
    have h : i.slot hs i.edge.word = j := by
      by_contra! hn
      exact hj (Finsupp.single_eq_of_ne (Ne.symm hn))
    subst j
    exact partnerNoncrossing_charge hs l i.edge hc hG


theorem coordinates_zeroWord (hs : 0 < spacing s) (hne : i.edge.word.val ≠ 0)
    (j : PartnerSlotIndex d D) (hj : j.2 = PartnerWalk.vacuumWord) :
    i.coordinates hs j = 0 := by
  by_cases hc : PartnerWalk.crossing s m i.edge.level
  · rw [coordinates, ite_eq_left hc]
    cases i.carried with
    | none => simp
    | some a =>
      simp only [crossingCoefficients, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro w _
      apply Finsupp.single_eq_of_ne
      intro he
      have ho : i.edge.word.val + w.val = 0 := by
        change (i.crossingOccupation w).val = 0
        exact (congrArg (fun k : PartnerSlotIndex d D => k.2.val) he).symm.trans
          (congrArg Subtype.val hj)
      apply hne
      ext b
      have hz := DFunLike.congr_fun ho b
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hz
      exact (Nat.add_eq_zero_iff.mp hz).1
  · rw [coordinates, ite_eq_right hc]
    apply Finsupp.single_eq_of_ne
    intro h
    exact hne ((congrArg (fun k : PartnerSlotIndex d D => k.2.val) h).symm.trans
      (congrArg Subtype.val hj))

end PartnerOutputIndex

end QG.Scalar.Microscopic
