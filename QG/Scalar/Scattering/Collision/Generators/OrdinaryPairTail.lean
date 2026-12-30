import QG.Scalar.Scattering.Collision.Generators.FullCollisionClosure
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! Bounds for high-count ordinary columns leaving the two-particle input. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- All surviving terms have zero spectators and outgoing active count greater
than the occupation cutoff, so restricting to higher degrees leaves the form exact. -/
theorem ordinaryPairTail_liftElement (N M : ℕ) {u v : x.H.E} (hu : finiteCount x 2 u)
    (hv : ∀ b ≤ N, x.F.wave b v =ᵐ[volume] 0) :
    liftElement p (higherOrdinaryBlock A c univ) M u v =
      liftElement p (higherOrdinaryBlock A c (Ioi N)) M u v := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hja : j ≤ a := by omega
  have hjb : j ≤ b := by omega
  by_cases ha : 2 < a
  · have hz : x.F.wave (a - j + j) u =ᵐ[volume] 0 := by
      rw [Nat.sub_add_cancel hja]
      exact (finiteCount_iff 2 u).mp hu a ha
    rw [lifted_zero_wave p _ _ _ (.inl hz), lifted_zero_wave p _ _ _ (.inl hz)]
  by_cases hb : b ≤ N
  · have hz : x.F.wave (b - j + j) v =ᵐ[volume] 0 := by
      rw [Nat.sub_add_cancel hjb]
      exact hv b hb
    rw [lifted_zero_wave p _ _ _ (.inr hz), lifted_zero_wave p _ _ _ (.inr hz)]
  by_cases hj0 : j = 0
  · have hdeg : N < a - j + (b - j) := by omega
    simp only [lifted, higherOrdinaryBlock, mem_univ, mem_Ioi, hdeg, and_true]
  · have hj2 : ¬ (2 ≤ a - j ∧ 2 ≤ b - j) := by omega
    simp only [lifted, ite_eq_right hj2]

/-- The positive degree reserve has tails tending to zero on each bounded
lab-energy band. -/
theorem ordinaryDegreeBudget_tail_tendsto {U : ℝ} (hU : 0 ≤ U) :
    Tendsto (fun N : ℕ => ∑' d, ordinaryDegreeBudget U 0 (Ioi N) d) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (summable_ordinaryDegreeBudget hU 0 univ)
    (g := fun _ : ℕ => (0 : ℝ))
    (f := fun (N d : ℕ) => ordinaryDegreeBudget U 0 (Ioi N) d) ?_ ?_
  · simpa only [tsum_zero] using h
  · intro d
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop d] with N hN
    simp [ordinaryDegreeBudget, not_lt.mpr hN]
  · exact Eventually.of_forall fun N d => by
      rw [Real.norm_of_nonneg (ordinaryDegreeBudget_nonneg hU _ _ _)]
      by_cases hN : N < d
      · simp [ordinaryDegreeBudget, hN]
      · simpa [ordinaryDegreeBudget, hN] using ordinaryDegreeBudget_nonneg hU 0 univ d

end QG.Scalar.Scattering
