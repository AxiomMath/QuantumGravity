import QG.ScalarModel.StressSource
import QG.Canonical.BlackHoles.CommonSchedule

/-! Slow stress-source ranks with additional eventual constraints. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel

/-- Fixed-rank conditions can be retained while the rank tends slowly to infinity. -/
theorem slow_rank (b : ℕ → Amp) (c : Constants) (R : ℕ → ℝ → Prop)
    (hR : ∀ n, ∀ᶠ L in atTop, R n L) :
    ∃ q, Slow b c q ∧ ∀ᶠ L in atTop, R (q L) L := by
  let cost (m j : ℕ) : ℝ := normAmp (probeWeight c m (coordinate c b j))
  let C (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range n, cost m j
  have hcost (m j : ℕ) : 0 ≤ cost m j := Real.sqrt_nonneg _
  have hsub (n m j : ℕ) (hm : m ≤ n) (hj : j < n) : cost m j ≤ C n := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, cost m i :=
        Finset.single_le_sum (fun i _ => hcost m i) (Finset.mem_range.mpr hj)
      _ ≤ _ := Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg fun i _ => hcost l i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  obtain ⟨q, _, hq, hqpow, hCpow, hqR⟩ := QG.Canonical.BH.commonSchedule R C hR
  refine ⟨q, ⟨hq, fun m ε hε => ?_⟩, hqR.mono fun L h => h (q L) le_rfl⟩
  filter_upwards [hqpow ε hε, hCpow ε hε, hq.eventually_ge_atTop m] with L hqL hCL hm
  simp only [id_eq, zero_add] at hqL hCL
  refine ⟨(le_abs_self (q L : ℝ)).trans hqL, fun j hj => ?_⟩
  exact (hsub (q L) m j hm hj).trans ((le_abs_self _).trans hCL)

/-- At rank (n), retain the first (n+1) conditions of a countable family. -/
theorem slow_rank_countable (b : ℕ → Amp) (c : Constants) (R : ℕ → ℕ → ℝ → Prop)
    (hR : ∀ k n, ∀ᶠ L in atTop, R k n L) :
    ∃ q, Slow b c q ∧ ∀ᶠ L in atTop, ∀ k ≤ q L, R k (q L) L := by
  refine slow_rank b c (fun n L => ∀ k ≤ n, R k n L) fun n => ?_
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using
    (eventually_all_finset (Finset.range (n + 1))).2 (fun k _ => hR k n)

end QG.Scalar.Fields
