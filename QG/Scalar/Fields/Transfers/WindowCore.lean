import QG.Scalar.Fields.Occupation.SelectorWeight
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Sequences

/-! A subsequence on which the weighted moving boundary of the fitted column vanishes. -/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace QG.Scalar.Fields
open ScalarModel BH

/-- The squared selector weight on the dyadic scales has at most linear growth. -/
theorem selectorWeight_dyadic_sq_le : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ j : ℕ in atTop, selectorWeight (r j) ^ 2 ≤ C * (1 + (j : ℝ)) := by
  let E := Real.exp (Real.exp 1)
  let z (j : ℕ) := Real.log (E + r j)
  let D := Real.log (E + 1) + Real.log 2
  have hE : 0 < E := Real.exp_pos _
  have hD : 0 < D := add_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hz : Tendsto z atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun j => by linarith) hr)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def zero_lt_one
  refine ⟨8 + 2 * D, by positivity, ?_⟩
  filter_upwards [hz.eventually hlog, hz.eventually (eventually_ge_atTop (0 : ℝ))] with j hj hzj
  have hrj : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hz_le : z j ≤ D * (1 + (j : ℝ)) := by
    have hmul : E + r j ≤ (E + 1) * r j := by nlinarith
    have hh := Real.log_le_log (show 0 < E + r j by linarith) hmul
    rw [Real.log_mul (by linarith : E + 1 ≠ 0) (by linarith : r j ≠ 0), r, Real.log_pow] at hh
    change z j ≤ _ at hh
    have hlogE : 0 ≤ Real.log (E + 1) := (Real.log_pos (by linarith)).le
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    dsimp [D]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog_sq : (Real.log (z j)) ^ 2 ≤ z j := by
    have hle : |Real.log (z j)| ≤ Real.sqrt (z j) := by
      simpa only [Real.norm_eq_abs, one_mul, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] using hj
    simpa only [sq_abs, Real.sq_sqrt hzj] using
      pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [selectorWeight_eq (zero_le_one.trans hrj)]
  change (2 + Real.log (z j)) ^ 2 ≤ _
  nlinarith [sq_nonneg (Real.log (z j) - 2), Nat.cast_nonneg (α := ℝ) j]

/-- The moving sums over a fixed-width natural interval form a summable sequence. -/
theorem summable_moving_Icc {f : ℕ → ℝ} (hf : Summable f) (a : ℕ) :
    Summable (fun n => ∑ j ∈ Finset.Icc (n - a) (n + a), f j) := by
  apply (summable_nat_add_iff a).mp
  have hs : Summable (fun n => ∑ i ∈ Finset.range (2 * a + 1), f (n + i)) :=
    summable_sum (fun i _ => (summable_nat_add_iff i).mpr hf)
  refine hs.congr fun n => ?_
  have he : Finset.Icc (n + a - a) (n + a + a) = Finset.Ico n (n + a + a + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.add_sub_cancel]
    omega
  rw [he, Finset.sum_Ico_eq_sum_range, show n + a + a + 1 - n = 2 * a + 1 by omega]

private theorem harmonic_subseq {g : ℕ → ℝ} (hg : Summable g) (hg₀ : ∀ n, 0 ≤ g n) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun n => (1 + (ns n : ℝ)) * g (ns n)) atTop (𝓝 0) := by
  let z (n : ℕ) := (1 + (n : ℝ)) * g n
  have hn (n : ℕ) : 0 ≤ z n := mul_nonneg (by positivity) (hg₀ n)
  have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, z n < ε := by
    by_contra h
    have hlow : ∀ᶠ n in atTop, ε ≤ z n := by simpa only [not_frequently, not_lt] using h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
    have hs : Summable (fun n : ℕ => ε / (1 + ((n + N : ℕ) : ℝ))) :=
      ((summable_nat_add_iff N).mpr hg).of_nonneg_of_le (fun n => div_nonneg hε.le (by positivity))
        (fun n => (div_le_iff₀ (by positivity)).mpr (by
          simpa only [z, mul_comm] using hN (n + N) (by omega)))
    have ho : Summable (fun n : ℕ => 1 / (1 + ((n + N : ℕ) : ℝ))) := by
      apply (summable_mul_left_iff (a := ε) hε.ne').mp
      simpa only [mul_one_div] using hs
    have hh : Summable (fun n : ℕ => 1 / (1 + (n : ℝ))) := (summable_nat_add_iff N).mp ho
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hh
  have hc : MapClusterPt 0 atTop z := (nhds_basis_Ioo (0 : ℝ)).mapClusterPt_iff_frequently.mpr
    (fun ⟨l, u⟩ ⟨hl, hu⟩ => (hfreq u hu).mono fun n h => ⟨hl.trans_le (hn n), h⟩)
  exact hc.tendsto_subseq

/-- The weighted sum in the moving boundary tends to zero on an increasing exhaustion. -/
theorem selectorWeight_moving_Icc_subseq {f : ℕ → ℝ} (hf : Summable f)
    (hf₀ : ∀ j, 0 ≤ f j) (a : ℕ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun n => selectorWeight (r (ns n + a)) ^ 2 *
      (∑ j ∈ Finset.Icc (ns n - a) (ns n + a), f j)) atTop (𝓝 0) := by
  let g (n : ℕ) := ∑ j ∈ Finset.Icc (n - a) (n + a), f j
  have hg₀ (n : ℕ) : 0 ≤ g n := Finset.sum_nonneg fun j _ => hf₀ j
  obtain ⟨ns, hns, hn⟩ := harmonic_subseq (summable_moving_Icc hf a) hg₀
  obtain ⟨C, hC, hweight⟩ := selectorWeight_dyadic_sq_le
  have hlim : Tendsto (fun n => C * (1 + (a : ℝ)) * ((1 + (ns n : ℝ)) * g (ns n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hn.const_mul (C * (1 + (a : ℝ)))
  refine ⟨ns, hns, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun n => mul_nonneg (sq_nonneg _) (hg₀ (ns n))) ?_⟩
  have ht : Tendsto (fun n => ns n + a) atTop atTop := (tendsto_add_atTop_nat a).comp hns.tendsto_atTop
  filter_upwards [ht.eventually hweight] with n h
  have hbound : selectorWeight (r (ns n + a)) ^ 2 ≤ C * (1 + (a : ℝ)) * (1 + (ns n : ℝ)) := by
    refine h.trans ?_
    rw [Nat.cast_add]
    have hx : 0 ≤ (a : ℝ) * (ns n : ℝ) := by positivity
    nlinarith [mul_nonneg hC.le hx]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbound (hg₀ (ns n))

private theorem summable_tail_tendsto {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' j, (Set.Ioi N).indicator f j) atTop (𝓝 0) := by
  have he (N : ℕ) : (∑' j, (Set.Ioi N).indicator f j) =
      (∑' j, f j) - ∑ j ∈ Finset.range (N + 1), f j := by
    have h := hf.sum_add_tsum_compl (s := Finset.range (N + 1))
    have hc : ((↑(Finset.range (N + 1)) : Set ℕ)ᶜ) = Set.Ioi N := by
      ext j
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, Set.mem_Ioi]
      omega
    rw [tsum_subtype, hc] at h
    linarith
  have h := (tendsto_const_nhds (x := ∑' j, f j)).sub
    (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h
  exact h.congr fun N => (he N).symm

/-- An error supported above the lower boundary, with weighted control on
    the boundary and unweighted control in the tail, vanishes in absolute sum
    along a strictly increasing exhaustion. -/
theorem selectorWeight_column_error_subseq {f : ℕ → ℝ} (hf : Summable f)
    (hf₀ : ∀ j, 0 ≤ f j) (a : ℕ) {K : ℝ} (hK : 0 ≤ K) (err : ℕ → ℕ → ℝ)
    (hlow : ∀ N j, j < N - a → err N j = 0)
    (hmid : ∀ N j, j ∈ Finset.Icc (N - a) (N + a) →
      |err N j| ≤ K * selectorWeight (r j) ^ 2 * f j)
    (hhigh : ∀ N j, N + a < j → |err N j| ≤ f j) :
    (∀ N, Summable (fun j => |err N j|)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun n => ∑' j, |err (ns n) j|) atTop (𝓝 0) := by
  classical
  let middle (N : ℕ) := (↑(Finset.Icc (N - a) (N + a)) : Set ℕ).indicator
    (fun j => K * selectorWeight (r (N + a)) ^ 2 * f j)
  let tail (N : ℕ) := (Set.Ioi (N + a)).indicator f
  have hm (N : ℕ) : Summable (middle N) :=
    (hf.mul_left (K * selectorWeight (r (N + a)) ^ 2)).indicator _
  have ht (N : ℕ) : Summable (tail N) := hf.indicator _
  have hpoint (N j : ℕ) : |err N j| ≤ middle N j + tail N j := by
    dsimp only [middle, tail]
    by_cases hj : j ∈ Finset.Icc (N - a) (N + a)
    · have hj_le := (Finset.mem_Icc.mp hj).2
      have hs : selectorWeight (r j) ^ 2 ≤ selectorWeight (r (N + a)) ^ 2 :=
        pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 3).trans (selectorWeight_lower _))
          (selectorWeight_mono (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le)) 2
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK) (hf₀ j)
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj),
        Set.indicator_of_notMem (show j ∉ Set.Ioi (N + a) from not_lt.mpr hj_le), add_zero]
      exact (hmid N j hj).trans hb
    · by_cases hbelow : j < N - a
      · have hu : j ≤ N + a := by omega
        rw [Set.indicator_of_notMem (show j ∉ (↑(Finset.Icc (N - a) (N + a)) : Set ℕ) from hj),
          hlow N j hbelow, abs_zero,
          Set.indicator_of_notMem (show j ∉ Set.Ioi (N + a) from not_lt.mpr hu), add_zero]
      · have habove : N + a < j := by
          simp only [Finset.mem_Icc] at hj
          omega
        rw [Set.indicator_of_notMem (show j ∉ (↑(Finset.Icc (N - a) (N + a)) : Set ℕ) from hj),
          Set.indicator_of_mem (show j ∈ Set.Ioi (N + a) from habove), zero_add]
        exact hhigh N j habove
  have hs (N : ℕ) : Summable (fun j => |err N j|) :=
    ((hm N).add (ht N)).of_nonneg_of_le (fun j => abs_nonneg _) (hpoint N)
  have hmiddle (N : ℕ) : (∑' j, middle N j) =
      K * (selectorWeight (r (N + a)) ^ 2 * (∑ j ∈ Finset.Icc (N - a) (N + a), f j)) := by
    rw [tsum_eq_sum (s := Finset.Icc (N - a) (N + a))
      (fun j hj => Set.indicator_of_notMem (show j ∉ (↑(Finset.Icc (N - a) (N + a)) : Set ℕ) from hj) _),
      ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (Finset.mem_coe.mpr hj) _
  obtain ⟨ns, hns, hb⟩ := selectorWeight_moving_Icc_subseq hf hf₀ a
  have htm : Tendsto (fun n => ∑' j, middle (ns n) j) atTop (𝓝 0) := by
    have h := hb.const_mul K
    rw [mul_zero] at h
    exact h.congr fun n => (hmiddle (ns n)).symm
  have htail : Tendsto (fun n => ∑' j, tail (ns n) j) atTop (𝓝 0) :=
    (summable_tail_tendsto hf).comp ((tendsto_add_atTop_nat a).comp hns.tendsto_atTop)
  have hM : Tendsto (fun n => (∑' j, middle (ns n) j) + ∑' j, tail (ns n) j) atTop (𝓝 0) := by
    simpa only [add_zero] using htm.add htail
  refine ⟨hs, ns, hns, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM
    (fun n => tsum_nonneg fun j => abs_nonneg _) ?_⟩
  intro n
  have h := (hs (ns n)).tsum_mono ((hm (ns n)).add (ht (ns n))) (hpoint (ns n))
  rwa [(hm (ns n)).tsum_add (ht (ns n))] at h

end QG.Scalar.Fields
