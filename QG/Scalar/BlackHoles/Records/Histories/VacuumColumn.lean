import QG.Scalar.BlackHoles.Records.Histories.ContactAverage
import QG.Scalar.BlackHoles.Records.Histories.ContactLaw

/-! Normalization and support of a single vacuum-input contact column. -/

noncomputable section
open scoped Classical BigOperators

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

private theorem vacuum_freq_pos (t : Schedule F d R s₀) (u : t.Port) : 0 < t.freq u :=
  (t.whole.1 (Set.mem_univ (t.index u))).2.1

private theorem stored_zero (u : ℕ) (r : ℕ) : stored d R 0 u r = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using stored_le d R 0 u r)

private theorem vacuum_indicator_sq (k m : ℕ) :
    ‖(if k = m then (1 : ℂ) else 0)‖ ^ 2 = if k = m then (1 : ℝ) else 0 := by
  split <;> simp_all

/-- The squared norms of the vacuum-input amplitudes sum to one
over the finite output alphabet at a reachable level. -/
theorem vacuumColumn_sum (t : Schedule F d R s₀) (u : t.Port) (hR : 0 < R)
    {s : ℕ} (hs : s ≤ s₀) (r : ℕ) :
    (∑ k : Fin (s₀ + 1), ‖contact t u s r 0 k.val‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖contact t u s r 0 k‖ ^ 2)]
  by_cases hz : s = 0
  · simp [contact, hz, exception, stored_zero, vacuum_indicator_sq]
  have hcap : ¬ s₀ < s := not_lt.mpr hs
  by_cases he : exception t u s
  · have hk : 1 < s₀ + 1 := Nat.lt_succ_of_le ((show 1 ≤ s from he.2.2.1).trans hs)
    simp [contact, hcap, he, vacuum_indicator_sq, hk]
  let j := t.freq u
  let n := stored d R s j r
  let z := massLevel d R s * massLevel d R j
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree z
  have hn : n ≤ s₀ := (stored_le d R s j r).trans ((Nat.div_le_self _ _).trans hs)
  have hz' : 0 < z := by
    have hg : 0 < gap d R := div_pos d.positive.2.1 hR
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hj : 0 < (j : ℝ) := Nat.cast_pos.mpr (vacuum_freq_pos t u)
    exact mul_pos (mul_pos hs' hg) (mul_pos hj hg)
  obtain ⟨htrans, hreflect⟩ := vacuum_scattering F (t.lineAt u) hz'
  have hcontact (k : ℕ) : contact t u s r 0 k =
      if k ≤ n then passive (scattering F (t.lineAt u) z) n 0 k else 0 := by
    simp [contact, hcap, he, hz, n, j, z]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), ‖contact t u s r 0 k‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hn))
      intro k _ hk
      have hk' : ¬ k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [hcontact, hk']
    _ = ∑ k ∈ Finset.range (n + 1), T^k * (1-T)^(n-k) * (n.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hcontact, ite_eq_left hkn, passive_vacuum _ hkn, htrans, hreflect]
      change (n.choose k : ℝ) * T^k * (1-T)^(n-k) = _
      ring
    _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

/-- Each nonzero vacuum-input amplitude spends an available number
of energy units and preserves a valid internal label at the output level. -/
theorem vacuumColumn_support (t : Schedule F d R s₀) (u : t.Port) {s r k : ℕ}
    (hs : s ≤ s₀) (hr : r < D d R s) (hk : contact t u s r 0 k ≠ 0) :
    k * t.freq u ≤ s ∧ r < D d R (s - k * t.freq u) := by
  have hcap : ¬ s₀ < s := not_lt.mpr hs
  by_cases hz : s = 0
  · have hk0 : k = 0 := by
      by_contra hne
      exact hk (by simp [contact, hz, exception, stored_zero, hne])
    simpa [hk0] using hr
  by_cases he : exception t u s
  · have hk1 : k = 1 := by
      by_contra hne
      exact hk (by simp [contact, hcap, he, hne])
    obtain ⟨_, hj, hspos, hD⟩ := he
    have hr0 : r = 0 := by omega
    have hpositive : 0 < D d R (s - 1) := dim_pos d R (s - 1)
    simpa [hk1, hj, hr0] using And.intro (show 1 ≤ s from hspos) hpositive
  let j := t.freq u
  have hkn : k ≤ stored d R s j r := by
    by_contra hne
    exact hk (by simp [contact, hcap, he, show ¬ k ≤ stored d R s (t.freq u) r from hne])
  have hj := vacuum_freq_pos t u
  have hks : k * j ≤ s :=
    (Nat.le_div_iff_mul_le hj).mp (hkn.trans (stored_le d R s j r))
  have hmem : r ∈ (Finset.range (D d R s)).filter (fun r => k ≤ stored d R s j r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hkn⟩
  rw [stored_tail d R s j k hj, ite_eq_left hks] at hmem
  exact ⟨hks, Finset.mem_range.mp hmem⟩

/-- The support statement in terms of the squared norm used in the path sum. -/
theorem vacuumColumn_sq_support (t : Schedule F d R s₀) (u : t.Port) {s r k : ℕ}
    (hs : s ≤ s₀) (hr : r < D d R s) (hk : ‖contact t u s r 0 k‖ ^ 2 ≠ 0) :
    k * t.freq u ≤ s ∧ r < D d R (s - k * t.freq u) :=
  vacuumColumn_support t u hs hr (fun h => hk (by simp [h]))

end QG.Scalar.Records
