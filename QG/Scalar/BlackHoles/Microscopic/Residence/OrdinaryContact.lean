import QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactOrthogonality
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactPhases

/-! The reciprocal completion on the actual finite outgoing address set
of the stationary contact. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix ComplexConjugate BigOperators

namespace QG.Scalar.Microscopic

open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private amplitude_address_of_ne_zero reached_of_amplitude_ne_zero from
  QG.Scalar.BlackHoles.Microscopic.Residence.ContactOrthogonality

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)

/-- The nonempty outgoing addresses with the actual participating list. -/
def OrdinaryOutgoing (m : ℕ) :=
  {b : Address // acceptable d m b ∧ b.2.2 ≠ 0 ∧ part b.2.2 (D.I m)}

instance (m : ℕ) : Fintype (OrdinaryOutgoing D m) := by
  let _ : Finite (CavityWords (D.I m) m) := cavityWords_finite (fun i hi => ((D.bands m i).mp hi).1)
  let encode (b : OrdinaryOutgoing D m) :
      (Σ l : Fin (m + 1), Fin (dimension d l.val)) × CavityWords (D.I m) m :=
    (⟨⟨b.val.1, by have h := b.property.1.1; omega⟩, ⟨b.val.2.1, b.property.1.2.1⟩⟩,
      ⟨b.val.2.2, b.property.2.2, by have h := b.property.1.1; omega⟩)
  have henc : Function.Injective encode := by
    intro b b' h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.1.val) h)
      (Prod.ext (congrArg (fun p => p.1.2.val) h) (congrArg (fun p => p.2.val) h))
  let _ := Finite.of_injective encode henc
  exact Fintype.ofFinite _

private def physicalColumns (m : ℕ) : Matrix (OrdinaryOutgoing D m) (Fin (dimension d m)) ℂ :=
  fun b j => IdleLaw.amplitude D F m j.val b.val

private theorem amplitude_acceptable {m j : ℕ} {b : Address}
    (h : IdleLaw.amplitude D F m j b ≠ 0) : acceptable d m b := by
  unfold IdleLaw.amplitude at h
  split at h
  · dsimp only at h
    split at h
    next hi => exact hi.2
    next => exact False.elim (h rfl)
  · exact False.elim (h rfl)

private theorem nonzeroAddress_supported {m j : ℕ} {b : Address}
    (h : IdleLaw.amplitude D F m j b ≠ 0) : part b.2.2 (D.I m) := by
  obtain ⟨ν, k, hν, hr⟩ := reached_of_amplitude_ne_zero D F h
  have ha := (amplitude_address_of_ne_zero D F hν hr h).1
  intro i hi
  apply hν.1.1
  exact Finsupp.mem_support_iff.mpr fun he =>
    (Finsupp.mem_support_iff.mp hi) (Nat.eq_zero_of_le_zero (he ▸ ha i))

private theorem address_eq_of_nonzero {m j k : ℕ} {b : Address} {ν : IdleLaw.Word}
    (hν : reaches D m ν k) (hr : D.label (D.I m) m ν k = j)
    (h : IdleLaw.amplitude D F m j b ≠ 0) :
    b = contactAddress D m k ν b.2.2 := by
  have hb := amplitude_acceptable D F h
  have ha := (amplitude_address_of_ne_zero D F hν hr h).2
  have hbe : b.1 = m - index b.2.2 := by have e := hb.1; omega
  exact Prod.ext hbe (Prod.ext (ha.trans (congrArg (fun l => D.label (D.I m) l (ν - b.2.2) k) hbe)) rfl)

private theorem physicalColumns_rows (m : ℕ) (b : OrdinaryOutgoing D m)
    (i j : Fin (dimension d m)) (hi : physicalColumns D F m b i ≠ 0)
    (hj : physicalColumns D F m b j ≠ 0) : i = j := by
  have hb : b.val.1 = m - index b.val.2.2 := by have h := b.property.1.1; omega
  by_contra hn
  have he := common_word_offdiag_zero D F (m := m) (fun h => hn (Fin.ext h)) (α := b.val.2.2) (k := b.val.2.1)
  have hbe : (m - index b.val.2.2, b.val.2.1, b.val.2.2) = b.val := by
    rw [← hb]
  rw [hbe] at he
  exact (mul_ne_zero (by simpa [physicalColumns] using hi) hj) he

private def toTransmitted {I : Finset Bin} {ν : IdleLaw.Word} (a : IdleLaw.Word) : Transmitted I ν :=
  if h : a ≤ ν then fun i => ⟨a i, Nat.lt_succ_of_le (h i)⟩ else fun _ => 0

private theorem toTransmitted_word {I : Finset Bin} {ν α : IdleLaw.Word}
    (h : α ≤ ν) (ha : part α I) : transmittedWord (toTransmitted (I := I) (ν := ν) α) = α := by
  ext i
  by_cases hi : i ∈ I
  · rw [transmittedWord_apply _ hi, toTransmitted, dite_eq_left h]
  · have hz : α i = 0 := Finsupp.notMem_support_iff.mp fun he => hi (ha he)
    simp [transmittedWord, hi, hz]

private theorem physicalColumns_mass {m : ℕ} (hspace : 0 < spacing s) (hm : 0 < m)
    (j : Fin (dimension d m)) : ∑ b, ‖physicalColumns D F m b j‖ ^ 2 ≤ 1 := by
  let A := physicalColumns D F m
  let S := Finset.univ.filter (fun b => A b j ≠ 0)
  have hsum : (∑ b, ‖A b j‖ ^ 2) = ∑ b ∈ S, ‖A b j‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : A b j = 0 <;> simp [h]
  rw [hsum]
  by_cases hex : ∃ ν k, reaches D m ν k ∧ D.label (D.I m) m ν k = j.val
  · obtain ⟨ν, k, hν, hr⟩ := hex
    let e (b : OrdinaryOutgoing D m) : Transmitted (D.I m) ν := toTransmitted b.val.2.2
    have hw {b : OrdinaryOutgoing D m} (hb : b ∈ S) : transmittedWord (e b) = b.val.2.2 :=
      toTransmitted_word (amplitude_address_of_ne_zero D F hν hr (Finset.mem_filter.mp hb).2).1 b.property.2.2
    calc
      (∑ b ∈ S, ‖A b j‖ ^ 2) ≤ ∑ z : Transmitted (D.I m) ν, ‖emitted s F m ν (transmittedWord z)‖ ^ 2 := by
        refine Finset.sum_le_sum_of_injOn e ?_ (Finset.subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
        · intro b hb b' hb' he
          have he' := congrArg transmittedWord he
          rw [hw hb, hw hb'] at he'
          apply Subtype.ext
          rw [address_eq_of_nonzero D F hν hr (Finset.mem_filter.mp hb).2,
            address_eq_of_nonzero D F hν hr (Finset.mem_filter.mp hb').2, he']
        · intro b hb
          have hc := (Finset.mem_filter.mp hb).2
          have hwa := (amplitude_address_of_ne_zero D F hν hr hc).1
          rw [hw hb]
          change ‖IdleLaw.amplitude D F m j.val b.val‖ ^ 2 ≤ _
          nth_rw 1 [address_eq_of_nonzero D F hν hr hc]
          rw [← hr, amplitude_contactAddress D F hν hwa]
      _ = 1 := emitted_norm_sq_sum s F m hν.1.1 (fun i hi =>
        mul_pos (mul_pos (Nat.cast_pos.mpr hm) hspace)
          (mul_pos (Nat.cast_pos.mpr ((D.bands m i).mp hi).1) hspace))
  · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb =>
      hex (reached_of_amplitude_ne_zero D F (Finset.mem_filter.mp hb).2)
    simp [hS]

/-- The exact reciprocal unitary on the vacuum axes and all possible
nonempty outputs in the canonical finite participating list. -/
def ordinaryContact (m : ℕ) (U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    Matrix (Fin (dimension d m) ⊕ OrdinaryOutgoing D m)
      (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ := phasedContact (physicalColumns D F m) U

theorem ordinaryContact_unitary {m : ℕ} (hspace : 0 < spacing s) (hm : 0 < m)
    {U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (dimension d m)) ℂ) :
    ordinaryContact D F m U ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ OrdinaryOutgoing D m) ℂ ∧
      (ordinaryContact D F m U)ᵀ = ordinaryContact D F m U :=
  phasedContact_unitary _ (physicalColumns_rows D F m) (physicalColumns_mass D F hspace hm) hU

theorem ordinaryContact_read (m : ℕ) (U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (b : OrdinaryOutgoing D m) (j : Fin (dimension d m)) :
    ordinaryContact D F m U (.inr b) (.inl j) =
      ∑ i, IdleLaw.amplitude D F m i.val b.val * U i j :=
  phasedContact_nonzero_read _ _ (physicalColumns_rows D F m) _ _

theorem ordinaryContact_outside {m : ℕ} (U : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (b : Address) (hb : ¬ (acceptable d m b ∧ part b.2.2 (D.I m))) (j : Fin (dimension d m)) :
    ∑ i, IdleLaw.amplitude D F m i.val b * U i j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : IdleLaw.amplitude D F m i.val b = 0 := by
    by_contra he
    exact hb ⟨amplitude_acceptable D F he, nonzeroAddress_supported D F he⟩
  rw [h, zero_mul]

end QG.Scalar.Microscopic
