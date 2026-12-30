import QG.Canonical.Passage
import Mathlib.Data.Finset.Sort

/-! Finite bracket dates on a common regular mesh, including both slot
faces and the requested prefix. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel.Lab QG.Canonical.Timing

/-- Insert all requested dates in the same finite clock mesh. The cost of
inserting dates is at most their cardinality, even when some coincide
with the uniform mesh or with each other. -/
theorem clockMesh_with_dates {L U S : ℝ} {n : ℕ} (_hS : 0 < S) (hn : 0 < n)
    (hLU : L ≤ U) (hSlab : U - L ≤ 5 * S)
    (marks : Finset ℝ) (hMarks : (↑marks : Set ℝ) ⊆ Set.Icc L U)
    (hCount : marks.card ≤ 8 * n + 40) :
    ∃ k : ℕ, ∃ dates : Fin (k + 1) → ℝ,
      mesh dates L U S n ∧ (↑marks : Set ℝ) ⊆ Set.range dates := by
  classical
  let N := 5 * n^6
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  let d := (U - L) / (N : ℝ)
  have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hLU) hN.le
  have hEnd : L + (N : ℝ) * d = U := by
    dsimp [d]
    rw [mul_div_cancel₀ _ hN.ne']
    ring
  have hStep : d ≤ S / (n : ℝ)^6 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := (div_le_div_iff₀ hN (pow_pos hn' 6)).2
      (show (U - L) * (n : ℝ)^6 ≤ S * (N : ℝ) by
        dsimp [N]
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hSlab (pow_nonneg hn'.le 6)])
    exact h
  let uniform : Fin (N+1) → ℝ := fun j => L + (j.val : ℝ) * d
  let grid : Finset ℝ := (Finset.univ.image uniform) ∪ marks
  have hEnds : L ∈ grid ∧ U ∈ grid := by
    constructor
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [uniform]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, hEnd⟩)
  have hGrid : (↑grid : Set ℝ) ⊆ Set.Icc L U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hm | hm
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      have hj : (j.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
      refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hd0), ?_⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hj hd0) L).trans_eq hEnd
    · exact hMarks (show x ∈ (↑marks : Set ℝ) from hm)
  let k := grid.card - 1
  have hk : grid.card = k+1 := by
    dsimp [k]
    have hne : 0 < grid.card := Finset.card_pos.mpr ⟨L, hEnds.1⟩
    omega
  let dates : Fin (k+1) ↪o ℝ := grid.orderEmbOfFin hk
  have hRange : Set.range dates = ↑grid := Finset.range_orderEmbOfFin _ _
  have hd := dates.monotone
  have hL : dates 0 = L := by
    obtain ⟨i, hi⟩ := hRange ▸ (show L ∈ (↑grid : Set ℝ) from hEnds.1)
    exact le_antisymm ((hd (Fin.zero_le i)).trans_eq hi)
      (hGrid (hRange ▸ Set.mem_range_self (0 : Fin (k+1)))).1
  have hU : dates (Fin.last k) = U := by
    obtain ⟨i, hi⟩ := hRange ▸ (show U ∈ (↑grid : Set ℝ) from hEnds.2)
    exact le_antisymm (hGrid (hRange ▸ Set.mem_range_self (Fin.last k))).2
      (hi.symm.trans_le (hd (Fin.le_last i)))
  have hGap (i : Fin k) : dates i.succ - dates i.castSucc ≤ d := by
    let a := dates i.castSucc
    let b := dates i.succ
    have ha : L ≤ a := (hGrid (hRange ▸ Set.mem_range_self i.castSucc)).1
    have hb : b ≤ U := (hGrid (hRange ▸ Set.mem_range_self i.succ)).2
    have hab : a < b := dates.strictMono (Fin.castSucc_lt_succ (i := i))
    have hU₀ : L < U := ha.trans_lt (hab.trans_le hb)
    have hdpos : 0 < d := div_pos (sub_pos.mpr hU₀) hN
    by_contra! hWide
    let t := (a-L)/d
    let m := ⌊t⌋₊ + 1
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hdpos.le
    have htN : t < N := (div_lt_iff₀ hdpos).2 (by linarith [hEnd])
    have hm : m ≤ N := Nat.succ_le_of_lt ((Nat.floor_lt (n := N) ht0).2 htN)
    have htm : t < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one t
    have hmt : (m : ℝ) ≤ t+1 := by
      simpa [m] using add_le_add_right (Nat.floor_le ht0) (1 : ℝ)
    let j : Fin (N+1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hMid : a < uniform j ∧ uniform j < b := by
      have hEq : t*d = a-L := div_mul_cancel₀ _ hdpos.ne'
      have hlow := mul_lt_mul_of_pos_right htm hdpos
      have hupp := mul_le_mul_of_nonneg_right hmt hdpos.le
      change a < L + (m : ℝ) * d ∧ L + (m : ℝ) * d < b
      refine ⟨by linarith, ?_⟩
      rw [add_mul, one_mul, hEq] at hupp
      change d < b-a at hWide
      linarith
    have hj : uniform j ∈ grid := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    obtain ⟨r, hr⟩ := hRange ▸ (show uniform j ∈ (↑grid : Set ℝ) from hj)
    rw [← hr] at hMid
    have hleft := dates.lt_iff_lt.mp hMid.1
    have hright := dates.lt_iff_lt.mp hMid.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hleft hright
    omega
  have hUniform : (Finset.univ.image uniform).card ≤ N + 1 :=
    Finset.card_image_le.trans (by simp)
  have hCard : grid.card ≤ (N + 1) + (8*n+40) :=
    (Finset.card_union_le (Finset.univ.image uniform) marks).trans (add_le_add hUniform hCount)
  refine ⟨k, dates, ⟨hd, hL, hU, fun i => (hGap i).trans hStep, ?_⟩, ?_⟩
  · change grid.card ≤ (N+1) + (8*n+40) at hCard
    omega
  · rw [hRange]
    exact fun u hu => Finset.mem_union_right _ hu

/-- Choose equal bracket offsets that contain every crossing of the
translated pulse and separate the two confidence readings. -/
theorem clockBracket_at_slot {S δ Δ : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n)
    (hΔ : S * Δ ≤ δ * window S n)
    (hwidth : 2 * S / (n : ℝ)^4 < δ * window S n)
    (a : ℝ × ℝ) :
    Bracket S n δ a.1 (a.1 - δ*window S n) (a.1 + δ*window S n) ∧
    ∀ θ : ℝ, |θ| ≤ Δ → a.1 - S*θ ∈ Set.Icc (a.1 - δ*window S n) (a.1 + δ*window S n) := by
  have hscale : 0 ≤ 2*S/(n : ℝ)^4 := by positivity
  refine ⟨⟨by ring_nf; rfl, by linarith, by linarith, le_rfl⟩, fun θ hθ => ?_⟩
  obtain ⟨hl, hr⟩ := abs_le.mp hθ
  have hx := mul_le_mul_of_nonneg_left hr hS.le
  have hy := mul_le_mul_of_nonneg_left hl hS.le
  rw [mul_neg] at hy
  exact ⟨by linarith, by linarith⟩

end QG.Scalar.Laboratory
