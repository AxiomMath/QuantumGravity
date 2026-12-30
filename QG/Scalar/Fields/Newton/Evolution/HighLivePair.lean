import QG.Scalar.Fields.Newton.Evolution.HighLiveShell

/-! A common two-term representation of the selected live dyads. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open Canonical.CellRegion (scale)

set_option autoImplicit false

universe u

private theorem high_live_nonempty {a d : ℝ} {B : Finset ℕ}
    (ha : 0 < a) (hd : 2*a ≤ d) (h : HighLive a d B) : B.Nonempty := by
  have hExists : ∃ k : ℕ, d/a < (2 : ℝ)^k :=
    pow_unbounded_of_one_lt (d/a) (by norm_num)
  let m := Nat.find hExists
  have hm : d/a < (2 : ℝ)^m := Nat.find_spec hExists
  have hm₀ : m ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hm
    have hLower : (1 : ℝ) ≤ d/a := (le_div_iff₀ ha).mpr (by linarith)
    exact hm.not_ge hLower
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
  have hLower : a*scale k ≤ d := by
    have hBefore : (2 : ℝ)^k ≤ d/a :=
      le_of_not_gt (Nat.find_min hExists (by omega : k < m))
    simpa only [scale, mul_comm a] using (le_div_iff₀ ha).mp hBefore
  have hUpper : d < a*scale (k+1) := by
    rw [hk] at hm
    simpa only [scale, mul_comm a] using (div_lt_iff₀ ha).mp hm
  have hDouble : scale (k+1) = 2*scale k := by
    rw [scale, scale, pow_succ, mul_comm]
  have hPositive : 0 < a*scale k := by unfold scale; positivity
  by_cases hSplit : d < 31/16*a*scale k
  · exact ⟨k, (h k).mpr ⟨by linarith only [hLower, hPositive], hSplit⟩⟩
  · refine ⟨k+1, (h (k+1)).mpr ⟨?_, ?_⟩⟩
    · rw [hDouble]
      linarith only [le_of_not_gt hSplit, hPositive]
    · rw [hDouble] at hUpper ⊢
      linarith only [hUpper, hPositive]

/-- An eventually live bank gives two shared indices and a shared weight
for sums in every real module. On a singleton the second weight is zero. -/
theorem high_live_pair {a : ℝ} (ha : 0 < a) {d₀ : ℕ → ℝ} {B : ℕ → Finset ℕ}
    (h : ∀ᶠ n in atTop, 2*a ≤ d₀ n ∧ HighLive a (d₀ n) (B n)) :
    ∃ i j : ℕ → ℕ, ∃ w : ℕ → ℝ, ∀ᶠ n in atTop,
      i n ∈ B n ∧ j n ∈ B n ∧ w n ∈ Icc 0 1 ∧
        ∀ (V : Type u) [AddCommMonoid V] [Module ℝ V] (f : ℕ → V),
          ∑ l ∈ B n, f l = f (i n) + w n • f (j n) := by
  classical
  have hChoice (n : ℕ) : ∃ i j : ℕ, ∃ w : ℝ,
      (2*a ≤ d₀ n ∧ HighLive a (d₀ n) (B n)) →
        i ∈ B n ∧ j ∈ B n ∧ w ∈ Icc 0 1 ∧
          ∀ (V : Type u) [AddCommMonoid V] [Module ℝ V] (f : ℕ → V),
            ∑ l ∈ B n, f l = f i + w • f j := by
    by_cases hn : 2*a ≤ d₀ n ∧ HighLive a (d₀ n) (B n)
    · have hPositive := Finset.card_pos.mpr (high_live_nonempty ha hn.1 hn.2)
      have hCard := hn.2.card ha
      rcases (show (B n).card = 1 ∨ (B n).card = 2 by omega) with hOne | hTwo
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hOne
        refine ⟨i, i, 0, fun _ => ⟨by simp [hi], by simp [hi], ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
        intro V _ _ f
        simp [hi]
      · obtain ⟨i, j, hij, hPair⟩ := Finset.card_eq_two.mp hTwo
        refine ⟨i, j, 1, fun _ => ⟨by simp [hPair], by simp [hPair], ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
        intro V _ _ f
        rw [hPair, Finset.sum_pair hij, one_smul]
    · exact ⟨0, 0, 0, fun hn' => (hn hn').elim⟩
  choose i j w hChosen using hChoice
  exact ⟨i, j, w, h.mono hChosen⟩

end QG.Scalar.Fields
