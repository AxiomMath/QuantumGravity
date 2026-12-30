import QG.Scalar.BlackHoles.Microscopic.Partners.Walk
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Semifield

/-! Collective scalar contacts. A subset of distinct low members is
sorted against the fixed adjacent pair sums. The low members can be
read back from the occupation word even when high members coincide. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

def terminalPairDebit (m n : ℕ) (i : Fin n) : ℕ := m / n + if i.val < m % n then 1 else 0

private theorem sum_terminalPairDebit (m n : ℕ) (hn : 0 < n) : ∑ i : Fin n, terminalPairDebit m n i = m := by
  unfold terminalPairDebit
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => m / n + if i < m % n then 1 else 0)]
  rw [Finset.sum_add_distrib]
  have hI : (Finset.range n).filter (· < m % n) = Finset.range (m % n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hi.trans (Nat.mod_lt m hn), hi⟩⟩
  rw [← Finset.sum_filter, hI]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact Nat.div_add_mod m n

private theorem terminalPairDebit_mem (m n : ℕ) (hn : 0 < n) (i : Fin n) :
    (terminalPairDebit m n i : ℝ) ∈ Set.Icc (⌊(m : ℝ) / n⌋ : ℝ) (⌈(m : ℝ) / n⌉ : ℝ) := by
  have hfloor : ⌊(m : ℝ) / n⌋ = (m / n : ℕ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]
  have hdiv : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n := by
    simpa only [hfloor, Int.cast_natCast] using Int.floor_le ((m : ℝ) / n)
  rw [hfloor]
  constructor
  · exact_mod_cast (Nat.le_add_right _ _ : m / n ≤ terminalPairDebit m n i)
  · by_cases hi : i.val < m % n
    · have hmod : 0 < m % n := Nat.zero_lt_of_lt hi
      have hlt : ((m / n : ℕ) : ℝ) < (m : ℝ) / n := by
        apply (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
        exact_mod_cast (show (m / n) * n < m by
          have hd := Nat.div_add_mod m n
          rw [mul_comm] at hd
          omega)
      have hI : ((m / n : ℕ) : ℤ) < ⌈(m : ℝ) / n⌉ := by
        exact (Int.cast_lt (R := ℝ)).mp (by simpa only [Int.cast_natCast] using
          (hlt.trans_le (Int.le_ceil ((m : ℝ) / n))))
      have hs := Int.add_one_le_iff.mpr hI
      exact_mod_cast (by simpa [terminalPairDebit, hi] using hs : (terminalPairDebit m n i : ℤ) ≤ ⌈(m : ℝ) / n⌉)
    · simpa [terminalPairDebit, hi] using hdiv.trans (Int.le_ceil ((m : ℝ) / n))

private abbrev Subsets (I : Finset ℕ) (n : ℕ) := {S : Finset ℕ // S ∈ I.powersetCard n}

private def lowDigit {I : Finset ℕ} {n : ℕ} (a : Subsets I n) (i : Fin n) : ℕ :=
  a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.property).2 i

private theorem lowDigit_mem {I : Finset ℕ} {n : ℕ} (a : Subsets I n) (i : Fin n) :
    lowDigit a i ∈ I :=
  (Finset.mem_powersetCard.mp a.property).1 (Finset.orderEmbOfFin_mem ..)

private def terminalWord (m : ℕ) {I : Finset ℕ} {n : ℕ} (a : Subsets I n) : IdleLaw.Word :=
  ∑ i : Fin n, (Finsupp.single (monopole, lowDigit a i) 1 +
    Finsupp.single (monopole, terminalPairDebit m n i - lowDigit a i) 1)

private theorem terminalWord_index (m : ℕ) {I : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (a : Subsets I n) (ha : ∀ i, lowDigit a i ≤ terminalPairDebit m n i) :
    index (terminalWord m a) = m := by
  have indexSingle (k : ℕ) : index (Finsupp.single (monopole,k) 1) = k := by simp [index]
  let hom : IdleLaw.Word →+ ℕ := ⟨⟨index, rfl⟩, index_add⟩
  change hom (∑ i : Fin n, (Finsupp.single (monopole, lowDigit a i) 1 +
    Finsupp.single (monopole, terminalPairDebit m n i - lowDigit a i) 1)) = m
  rw [map_sum]
  calc
    _ = ∑ i : Fin n, terminalPairDebit m n i := by
      apply Finset.sum_congr rfl
      intro i _
      change index (_ + _) = _
      rw [index_add, indexSingle, indexSingle]
      exact Nat.add_sub_of_le (ha i)
    _ = _ := sum_terminalPairDebit m n hn

private theorem lowDigit_detect (m : ℕ) {I : Finset ℕ} {n : ℕ}
    (hsep : ∀ u ∈ I, ∀ v ∈ I, ∀ i : Fin n, u < terminalPairDebit m n i - v)
    (a : Subsets I n) (j : ℕ) (hj : j ∈ I) :
    terminalWord m a (monopole,j) ≠ 0 ↔ j ∈ a.val := by
  have hne (i : Fin n) : (monopole, terminalPairDebit m n i - lowDigit a i) ≠ (monopole, j) := by
    intro h
    exact (ne_of_gt (hsep j hj _ (lowDigit_mem a i) i)) (congrArg Prod.snd h)
  unfold terminalWord
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, hne,
    ite_false, add_zero]
  have hr := Finset.range_orderEmbOfFin a.val (Finset.mem_powersetCard.mp a.property).2
  constructor
  · intro hz
    by_contra h
    apply hz
    apply Finset.sum_eq_zero
    intro i _
    have hi : lowDigit a i ≠ j := by
      intro he
      exact h (he ▸ Finset.orderEmbOfFin_mem ..)
    simp [hi]
  · intro h hz
    obtain ⟨i, hi⟩ : j ∈ Set.range (a.val.orderEmbOfFin (Finset.mem_powersetCard.mp a.property).2) := by
      rwa [hr]
    change lowDigit a i = j at hi
    have h0 := Finset.single_le_sum (f := fun i : Fin n =>
      if (monopole, lowDigit a i) = (monopole, j) then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₁ : (1 : ℕ) ≤ ∑ i : Fin n,
        if (monopole, lowDigit a i) = (monopole, j) then 1 else 0 := by
      simpa only [hi, ite_true] using h0
    rw [hz] at h₁
    omega

/-- There are `I.card.choose (terminalSize d / 2)` distinct actual
bosonic terminal words whenever `I` fits in the common low-member
interval. Their sorted low labels are stored in the word itself. -/
def terminalWordEmbedding {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ) (I : Finset ℕ)
    (hn : 0 < terminalSize d / 2)
    (hI : ∀ v ∈ I, ∀ i : Fin (terminalSize d / 2),
      (v : ℝ) / terminalPairDebit m (terminalSize d / 2) i ∈ Set.Icc 0.4 0.45)
    (hp : ∀ i : Fin (terminalSize d / 2), 0 < terminalPairDebit m (terminalSize d / 2) i)
    (hsep : ∀ u ∈ I, ∀ v ∈ I, ∀ i : Fin (terminalSize d / 2),
      u < terminalPairDebit m (terminalSize d / 2) i - v) :
    Fin (I.card.choose (terminalSize d / 2)) ↪ {ν : IdleLaw.Word // terminal d m ν} := by
  let n := terminalSize d / 2
  have hcard : Fintype.card (Subsets I n) = I.card.choose n := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  let E := (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  refine E.trans ⟨fun a => ⟨terminalWord m a, ?_⟩, ?_⟩
  · have hx (i : Fin n) := hI _ (lowDigit_mem a i) i
    have hle (i : Fin n) : lowDigit a i ≤ terminalPairDebit m n i := by
      have h := (div_le_iff₀ (Nat.cast_pos.mpr (hp i))).mp (hx i).2
      have h' : (lowDigit a i : ℝ) ≤ (terminalPairDebit m n i : ℝ) :=
        h.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      exact_mod_cast h'
    have hsum (i : Fin n) : lowDigit a i + (terminalPairDebit m n i - lowDigit a i) = terminalPairDebit m n i :=
      Nat.add_sub_of_le (hle i)
    exact ⟨terminalWord_index m hn a hle, lowDigit a, fun i => terminalPairDebit m n i - lowDigit a i,
      fun i => by rw [hsum]; exact ⟨terminalPairDebit_mem m n hn i, hx i⟩, rfl⟩
  · intro a b hab
    have he := congrArg Subtype.val hab
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ I
    · rw [← lowDigit_detect m hsep a j hj, ← lowDigit_detect m hsep b j hj]
      exact iff_of_eq (congrArg (fun ν : IdleLaw.Word => ν (monopole,j) ≠ 0) he)
    · exact iff_of_false (fun ha => hj ((Finset.mem_powersetCard.mp a.property).1 ha))
        (fun hb => hj ((Finset.mem_powersetCard.mp b.property).1 hb))

end QG.Scalar.Microscopic
