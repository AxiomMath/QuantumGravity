import QG.Canonical.BlackHoles.PartnerWalk

/-! The physical crossing appends the partner word in the same slot.
The coherent coefficient factors with the entire unchanged spectator. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) (P : PartnerPorts.Data x H F d D)

private theorem center_mem_partnerPort (j : ℕ) :
    IdleLaw.mass s j ∈ PartnerPorts.portBand d j := by
  have he : 0 < d.ε := d.allowed.2.2.2.2.2.1.1
  change -(1 + d.ε) / 2 < (IdleLaw.mass s j - IdleLaw.mass s j) / (2 * Real.pi / period d) ∧
    (IdleLaw.mass s j - IdleLaw.mass s j) / (2 * Real.pi / period d) < (1 + d.ε) / 2
  rw [sub_self, zero_div]
  constructor <;> linarith

/-- Every oscillator in the physical partner packet is a positive
grid bin. The argument uses the exact frequency support on the chart. -/
theorem partnerUsedWords_positive (ν : IdleLaw.Word) (hν : ν ∈ P.usedWords)
    (i : Bin) (hi : i ∈ ν.support) : 0 < i.2 := by
  have hb := P.bands i.2 (P.usedLines ν hν i hi) (center_mem_partnerPort (d := d) i.2)
  have hr : 0 < r s.1 := by unfold r; positivity
  have hpos : 0 < IdleLaw.mass s i.2 :=
    (div_pos (Real.rpow_pos_of_pos hr _) (zero_lt_one.trans P.large)).trans_le hb.1
  by_contra! hi₀
  have he : i.2 = 0 := Nat.eq_zero_of_le_zero hi₀
  simp [IdleLaw.mass, he] at hpos

private theorem encoded_mem_usedWords (a : D.Index)
    (τ : IdleLaw.Word) (hτ : τ ∈ (P.angle a.1).support) (σ : Equiv.Perm (Fin 3)) :
    P.layout.encode a.2 τ σ ∈ P.usedWords := by
  apply Finset.mem_biUnion.mpr
  exact ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨τ, hτ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩⟩

private theorem word_support_apart {ν τ : IdleLaw.Word} (hν : PartnerWalk.disjointLines P ν)
    (hτ : τ ∈ P.usedWords) : Disjoint ν.support τ.support := by
  rw [Finset.disjoint_left]
  intro i hi hj
  have h := hν i hi i.2 (P.usedLines τ hτ i hj)
  exact Set.disjoint_left.mp h (center_mem_partnerPort (d := d) i.2) (center_mem_partnerPort (d := d) i.2)

private theorem slotWord_overlap (ν : PartnerWalk.Occupation) (v : Y.slot.rem.E) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ =
      conj (PartnerPorts.wordOverlap c H d 0 ν.val f) *
        ⟪x.F.expVec f, Y.slot.V PartnerWalk.vacuumWord v⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (Y.allocation ν f hf v)
  have he : PartnerPorts.wordOverlap c H d 0 ν.val f = insertions c H d f ν.val := rfl
  rw [he]
  simpa only [map_mul, inner_conj_symm, PartnerWalk.vacuumWord] using h

private theorem slotWord_append_overlap (ν : PartnerWalk.Occupation) (hν : PartnerWalk.disjointLines P ν.val)
    (τ : IdleLaw.Word) (hτ : τ ∈ P.usedWords) (v : Y.slot.rem.E) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, PartnerWalk.slotWord Y (ν.val + τ) v⟫_ℂ =
      ⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ * conj (PartnerPorts.wordOverlap c H d 0 τ f) := by
  have hp (i : Bin) (hi : i ∈ (ν.val + τ).support) : 0 < i.2 := by
    rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
    · exact ν.property i h
    · exact partnerUsedWords_positive P τ hτ i h
  rw [PartnerWalk.slotWord, dite_eq_left hp, slotWord_overlap Y ⟨ν.val + τ,hp⟩ v f hf,
    slotWord_overlap Y ν v f hf]
  have he : PartnerPorts.wordOverlap c H d 0 (ν.val + τ) f =
      PartnerPorts.wordOverlap c H d 0 ν.val f * PartnerPorts.wordOverlap c H d 0 τ f := by
    unfold PartnerPorts.wordOverlap
    exact Finsupp.prod_add_index_of_disjoint (word_support_apart P hν hτ) _
  change conj (PartnerPorts.wordOverlap c H d 0 (ν.val + τ) f) * _ = _
  rw [he, map_mul]
  ring

/-- This is the normalization in `PartnerWalk.Data`, for every
coherent probe and every original spectator vector. It includes the
alternating sign packet and the two possible scalar particle counts. -/
theorem partnerAppend_normalized (a : D.Index) (ν : PartnerWalk.Occupation)
    (hν : PartnerWalk.disjointLines P ν.val) (v : Y.slot.rem.E) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, PartnerWalk.append Y P a ν.val v⟫_ℂ =
      ⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ * ⟪x.F.expVec f, P.packet 0 a⟫_ℂ := by
  rw [P.expansion 0 a f hf]
  unfold PartnerWalk.append Finsupp.sum
  rw [inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [inner_smul_right]
  have hslot (σ : Equiv.Perm (Fin 3)) := slotWord_append_overlap Y P ν hν
    (P.layout.encode a.2 τ σ) (encoded_mem_usedWords P a τ hτ σ) v f hf
  by_cases ha : a.2.1 = true
  · simp only [PartnerPorts.signedOverlap, ite_eq_left ha, inner_smul_right, inner_sum, hslot]
    have hsum :
        (∑ σ : Equiv.Perm (Fin 3), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
          (⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ *
            conj (PartnerPorts.wordOverlap c H d 0 (P.layout.encode a.2 τ σ) f))) =
        ∑ σ : Equiv.Perm (Fin 3), ⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ *
          ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
            conj (PartnerPorts.wordOverlap c H d 0 (P.layout.encode a.2 τ σ) f)) := by
      apply Finset.sum_congr rfl
      intro σ _
      ring
    have hfactor := hsum.trans (Finset.mul_sum ..).symm
    rw [hfactor]
    ring
  · simp only [PartnerPorts.signedOverlap, ite_eq_right ha, hslot]
    ring

end QG.Scalar.Microscopic
