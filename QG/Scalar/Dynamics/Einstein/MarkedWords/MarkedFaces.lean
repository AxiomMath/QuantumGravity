import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Earlier histories and opening faces of a marked signed history. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Scalar.Fields (regular_restart)
open QG.Scalar.Geometry (energyData_zero followPrefixAt regularMark)
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

/-- Shortening the final wait of a marked history multiplies the two affine parameters. -/
private theorem marked_prefix_trans {d h k : History} (hm : Mark d h) (hk : Mark h k) :
    Mark d k := by
  rcases hk with rfl | ⟨j, hj, t, ht, rfl⟩
  · exact Or.inl rfl
  rcases hm with rfl | ⟨i, hi, s, hs, rfl⟩
  · simp at hj
  let p := prefixAt d i s
  change j < p.length at hj
  change Mark d (prefixAt p j t)
  have hp : p = d.take i ++ [(d[i].1, s * d[i].2)] := prefixAt_eq d hi s
  have hlen : (d.take i).length = i := List.length_take_of_le hi.le
  have hplen : p.length = i + 1 := by rw [hp, List.length_append, hlen]; rfl
  have hji : j ≤ i := Nat.lt_succ_iff.mp (by simpa only [hplen] using hj)
  have hjd : j < d.length := hji.trans_lt hi
  have hTake : p.take j = d.take j := by
    rw [hp, List.take_append_of_le_length (hlen.symm ▸ hji), List.take_take, min_eq_left hji]
  have hGet : p[j]? = some (d[j].1, if j < i then d[j].2 else s * d[j].2) := by
    by_cases hlt : j < i
    · rw [hp, List.getElem?_append_left (hlen.symm ▸ hlt), List.getElem?_take_of_lt hlt,
        List.getElem?_eq_getElem hjd, ite_eq_left hlt]
    · have heq : j = i := by omega
      simp only [heq, hp, List.getElem?_append_right hlen.le, hlen, Nat.sub_self,
        List.getElem?_cons_zero, lt_irrefl, ite_false]
  have hEntry := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hGet)
  rcases lt_or_eq_of_le hji with hlt | heq
  · refine Or.inr ⟨j, hjd, t, ht, ?_⟩
    rw [prefixAt_eq p hj, prefixAt_eq d hjd, hTake, hEntry, ite_eq_left hlt]
  · subst j
    have hts : t * s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
    refine Or.inr ⟨i, hi, t * s, hts, ?_⟩
    rw [prefixAt_eq p hj, prefixAt_eq d hi, hTake, hEntry, ite_eq_right (lt_irrefl _), mul_assoc]

/-- Every prefix of a marked history is again a mark of the original history. -/
theorem marked_take {d h : History} (hm : Mark d h) (i : ℕ) : Mark d (h.take i) := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    by_cases hi : i < h.length
    · apply marked_prefix_trans hm
      refine Or.inr ⟨i, hi, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [prefixAt_eq h hi, List.take_succ_eq_append_getElem hi, one_mul]
    · rw [List.take_of_length_le (show h.length ≤ i + 1 by omega)]
      exact hm

/-- The datum for each signed wait is the value at a protected opening face, up to a.e.
equality. Past the last wait the default zero impulse leaves the whole mark unchanged. -/
theorem marked_restart {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {d h : History} (hd : Canonical.Regular e d) (hm : Mark d h) (i : ℕ) :
    ∃ k, Mark d k ∧ Canonical.follow e k =ᵐ[volume] Canonical.restart e h i := by
  by_cases hi : i < h.length
  · have hk : Mark h (prefixAt h i 0) := Or.inr ⟨i, hi, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    refine ⟨prefixAt h i 0, marked_prefix_trans hm hk, ?_⟩
    obtain ⟨hy, δ, hδ, hyN, _⟩ := regular_restart e (regularMark e hd hm) hi
    rw [followPrefixAt e hi, zero_mul]
    exact (e.evolution _ δ hy hyN hδ).1.1
  · refine ⟨h, hm, ?_⟩
    have hlen : h.length ≤ i := le_of_not_gt hi
    rw [Canonical.restart, List.take_of_length_le hlen,
      List.getElem?_eq_none hlen, Option.getD_none, energyData_zero, add_zero]

end QG.Scalar.Dynamics.Einstein
