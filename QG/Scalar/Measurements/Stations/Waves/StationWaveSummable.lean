import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Unconditional summability from a scalar bound on squared finite sums. -/

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A summable scalar bound on the squared norms of finite sums also bounds
the unconditional sum in a complete normed group. -/
theorem stationWaveSummable {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {A : ℝ} {f : ι → ℝ} {y : ι → E} (hf : Summable f)
    (h : ∀ S : Finset ι, ‖∑ i ∈ S, y i‖^2 ≤ A * ∑ i ∈ S, f i) :
    Summable y ∧ ‖∑' i, y i‖^2 ≤ A * ∑' i, f i := by
  have hy : Summable y := by
    refine summable_iff_vanishing_norm.mpr (fun ε hε => ?_)
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (hf.mul_left A) (ε^2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht => ?_⟩
    have htail := hs t ht
    rw [← Finset.mul_sum, Real.norm_eq_abs] at htail
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((h t).trans_lt ((le_abs_self _).trans_lt htail))
  refine ⟨hy, ?_⟩
  have hleft : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, y i‖^2) atTop (𝓝 (‖∑' i, y i‖^2)) :=
    (continuous_norm.pow 2).continuousAt.tendsto.comp hy.hasSum
  have hright : Tendsto (fun s : Finset ι => A * ∑ i ∈ s, f i) atTop (𝓝 (A * ∑' i, f i)) := by
    simp_rw [Finset.mul_sum]
    exact hf.hasSum.mul_left A
  exact le_of_tendsto_of_tendsto' hleft hright h

end QG.Scalar.Measurements.Stations
