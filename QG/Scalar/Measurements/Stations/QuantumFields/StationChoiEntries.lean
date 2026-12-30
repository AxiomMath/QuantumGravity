import QG.Scalar.BlackHoles.Records.Memory.Units

/-! Matrix entries of the completed channels converge on the two test vectors. -/

noncomputable section

open Filter QG.ScalarModel
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Norm convergence of the factors on two vectors gives convergence of the
corresponding matrix entry of each pulled register unit. -/
theorem stationChoiEntries {H : Hilbert} {r α ι : Type} [Fintype r] [Fintype ι]
    (l : Filter α) (p₀ : r) (B : Channel H (Register r)) (B' : α → Channel H (Register r))
    (X : ι → r → Op H) (Y : α → ι → r → Op H) (D : α → Op H)
    (hB : ∀ p q, B.pull (mu p q) = ∑ i, (X i p).adjoint * X i q)
    (hB' : ∀ t p q, (B' t).pull (mu p q) = (∑ i, (Y t i p).adjoint * Y t i q) +
      if p = p₀ ∧ q = p₀ then (D t).adjoint * D t else 0)
    (u v : H.E)
    (hu : ∀ i p, Tendsto (fun t => Y t i p u) l (𝓝 (X i p u)))
    (hv : ∀ i p, Tendsto (fun t => Y t i p v) l (𝓝 (X i p v)))
    (du : Tendsto (fun t => D t u) l (𝓝 0))
    (dv : Tendsto (fun t => D t v) l (𝓝 0)) (p q : r) :
    Tendsto (fun t => ⟪u, (B' t).pull (mu p q) v⟫_ℂ) l
      (𝓝 ⟪u, B.pull (mu p q) v⟫_ℂ) := by
  have hSum : Tendsto (fun t => ∑ i, ⟪Y t i p u, Y t i q v⟫_ℂ) l
      (𝓝 (∑ i, ⟪X i p u, X i q v⟫_ℂ)) :=
    tendsto_finsetSum Finset.univ fun i _ => (hu i p).inner (𝕜 := ℂ) (hv i q)
  rw [hB]
  by_cases hFlag : p = p₀ ∧ q = p₀
  · simpa only [hB', ite_eq_left hFlag, add_apply, inner_add_right,
      sum_apply, inner_sum, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_left, add_zero] using hSum.add (du.inner (𝕜 := ℂ) dv)
  · simpa only [hB', ite_eq_right hFlag, add_zero, sum_apply, inner_sum, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right] using hSum

end QG.Scalar.Measurements.Stations
