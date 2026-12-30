import QG.ScalarModel.BlackHoles.Contacts
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering
import Mathlib.Data.Nat.Choose.Sum

/-! The one-contact law on the finite path alphabet. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

private theorem freq_pos (t : Schedule F d R s₀) (u : t.Port) : 0 < t.freq u :=
  (t.whole.1 (Set.mem_univ (t.index u))).2.1

private theorem contact_transmission_bounds (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) {s : ℕ} (hs : s ≠ 0) :
    let T := Γ F (t.lineAt u).type (t.lineAt u).degree
      (massLevel d R s * massLevel d R (t.freq u))
    0 ≤ T ∧ T ≤ 1 := by
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hs' : 0 < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hj : 0 < (t.freq u : ℝ) := by exact_mod_cast freq_pos t u
  have hx : 0 < massLevel d R s * massLevel d R (t.freq u) :=
    mul_pos (mul_pos hs' hg) (mul_pos hj hg)
  have h := QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high hx
  exact ⟨h.1.le, h.2⟩

/-- The ordinary contact weights and both deterministic branches are nonnegative. -/
theorem contactLaw_nonneg (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (s k : ℕ) :
    0 ≤ contactLaw t u s k := by
  by_cases hs : s = 0
  · rw [contactLaw, ite_eq_left hs]
    split <;> norm_num
  by_cases he : exception t u s
  · rw [contactLaw, ite_eq_right hs, ite_eq_left he]
    split <;> norm_num
  have hT := contact_transmission_bounds t hR u hs
  dsimp only at hT
  have h₁ := hT.1
  have h₂ := sub_nonneg.mpr hT.2
  rw [contactLaw, ite_eq_right hs, ite_eq_right he]
  exact Finset.sum_nonneg fun n _ => by positivity

/-- A contact can spend only the mass units available at its incoming level. -/
theorem contactLaw_support (t : Schedule F d R s₀) (u : t.Port) {s k : ℕ}
    (h : contactLaw t u s k ≠ 0) : k * t.freq u ≤ s := by
  by_cases hs : s = 0
  · have hk : k = 0 := by
      by_contra hn
      exact h (by simp [contactLaw, hs, hn])
    simp [hk]
  by_cases he : exception t u s
  · have hk : k = 1 := by
      by_contra hn
      exact h (by simp [contactLaw, hs, he, hn])
    obtain ⟨_, hj, hspos, _⟩ := he
    simpa only [hk, hj, mul_one] using (show 1 ≤ s from hspos)
  by_contra hn
  have hlt : s / t.freq u < k := lt_of_not_ge fun hk =>
    hn ((Nat.le_div_iff_mul_le (freq_pos t u)).mp hk)
  exact h (by simp [contactLaw, hs, he, Finset.Icc_eq_empty_of_lt hlt])

theorem dimension_mono (d : Mesh) {R : ℝ} (hR : 0 < R) : Monotone (D d R) := by
  have hg : 0 ≤ gap d R := div_nonneg d.positive.2.1.le hR.le
  intro s s' hs
  unfold D dim
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr ?_)
    d.positive.2.2.2.2.2.1.le
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hg

theorem multiplicity_sum (d : Mesh) {R : ℝ} (hR : 0 < R) {s j : ℕ} (hj : 0 < j) :
    (∑ n ∈ Finset.range (s / j + 1), (Driven.multiplicity d R s j n : ℝ)) = (D d R s : ℝ) := by
  let m := s / j
  let f (n : ℕ) : ℝ := if n ≤ m then (D d R (s - n * j) : ℝ) else 0
  have hterm (n : ℕ) (hn : n ∈ Finset.range (m + 1)) :
      (Driven.multiplicity d R s j n : ℝ) = f n - f (n + 1) := by
    have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hjn : n * j ≤ s := (Nat.le_div_iff_mul_le hj).mp hn'
    by_cases hnext : n + 1 ≤ m
    · have hnxt : (n + 1) * j ≤ s := (Nat.le_div_iff_mul_le hj).mp hnext
      have hmono : D d R (s - (n + 1) * j) ≤ D d R (s - n * j) :=
        dimension_mono d hR (Nat.sub_le_sub_left (Nat.mul_le_mul_right j (Nat.le_succ n)) s)
      simp only [Driven.multiplicity, f, ite_eq_left hjn, ite_eq_left hnxt, ite_eq_left hn',
        ite_eq_left hnext, Nat.cast_sub hmono]
    · have hnxt : ¬ (n + 1) * j ≤ s := fun h => hnext ((Nat.le_div_iff_mul_le hj).mpr h)
      simp only [Driven.multiplicity, f, ite_eq_left hjn, ite_eq_right hnxt, ite_eq_left hn', ite_eq_right hnext,
        Nat.sub_zero, sub_zero]
  change (∑ n ∈ Finset.range (m + 1), (Driven.multiplicity d R s j n : ℝ)) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' f]
  simp [f]

private theorem triangular_binomial_sum (m cap : ℕ) (hm : m ≤ cap) (w : ℕ → ℝ) (T : ℝ) :
    (∑ k : Fin (cap + 1), ∑ n ∈ Finset.Icc k.val m,
      w n * (n.choose k.val : ℝ) * T ^ k.val * (1 - T) ^ (n - k.val)) =
        ∑ n ∈ Finset.range (m + 1), w n := by
  have htri (k : ℕ) : Finset.Icc k m = (Finset.range (m + 1)).filter (fun n => k ≤ n) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  let kernel (k : ℕ) := ∑ n ∈ Finset.Icc k m,
    w n * (n.choose k : ℝ) * T ^ k * (1 - T) ^ (n - k)
  change (∑ k : Fin (cap + 1), kernel k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  unfold kernel
  simp_rw [htri, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hnc : n ≤ cap := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hm
  have hfilter : (Finset.range (cap + 1)).filter (fun k => k ≤ n) = Finset.range (n + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.right, fun hk => ⟨hk.trans hnc, hk⟩⟩
  rw [← Finset.sum_filter, hfilter]
  calc
    _ = w n * (∑ k ∈ Finset.range (n + 1), T ^ k * (1 - T) ^ (n - k) * (n.choose k : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = w n := by rw [← add_pow, add_sub_cancel, one_pow, mul_one]

/-- Summing over the path alphabet yields a normalized law at each reachable incoming level. -/
theorem contactLaw_sum (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) : ∑ k : Fin (s₀ + 1), contactLaw t u s k.val = 1 := by
  by_cases hz : s = 0
  · rw [Fin.sum_univ_eq_sum_range]
    simp [contactLaw, hz]
  by_cases he : exception t u s
  · have h₁ : 1 < s₀ + 1 := Nat.lt_succ_of_le ((show 1 ≤ s from he.2.2.1).trans hs)
    rw [Fin.sum_univ_eq_sum_range]
    simp [contactLaw, hz, he, h₁]
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree
    (massLevel d R s * massLevel d R (t.freq u))
  have hD : (D d R s : ℝ) ≠ 0 := by exact_mod_cast (dim_pos d R s).ne'
  have hsum := triangular_binomial_sum (s / t.freq u) s₀ ((Nat.div_le_self _ _).trans hs)
    (fun n => (Driven.multiplicity d R s (t.freq u) n : ℝ) / D d R s) T
  rw [← Finset.sum_div, multiplicity_sum d hR (freq_pos t u), div_self hD] at hsum
  simpa only [contactLaw, ite_eq_right hz, ite_eq_right he, T] using hsum

end QG.Scalar.Records
