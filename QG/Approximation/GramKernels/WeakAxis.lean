import QG.Approximation.GramKernels.CoherentStage

/-! Scalar directions of unit length uniformly weak on a precompact family of L² vectors. The frame is the existing unshaped scalar list. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {ε : ℝ}

def scalarAxis (P : WeightedAxes) (n : ℕ) : Slice := scalarSlot (P.modes.scalar n)

theorem scalar_orthonormal (P : WeightedAxes) :
    Orthonormal ℝ (inL2 ∘ scalarAxis P) :=
  orthonormal_iff_ite.mpr fun i j => (flat_eq_inner ..).symm.trans (P.split.2 i j)

theorem scalar_weak (P : WeightedAxes) (x : SliceL2) (he : 0 < ε) :
    ∀ᶠ n in atTop, |⟪inL2 (scalarAxis P n),x⟫_ℝ| ≤ ε := by
  have h := (Orthonormal.inner_products_summable x (scalar_orthonormal P)).tendsto_atTop_zero
  filter_upwards [h.eventually_le_const (sq_pos_of_pos he)] with n hn
  exact le_of_sq_le_sq hn he.le

theorem scalar_small (P : WeightedAxes) {K : Set SliceL2}
    (hk : TotallyBounded K) (he : 0 < ε) :
    ∃ f : Test, flat (scalarSlot f) (scalarSlot f) = 1 ∧
      ∀ x ∈ K, |⟪inL2 (scalarSlot f),x⟫_ℝ| ≤ ε := by
  obtain ⟨s,_,hs,ht⟩ := Metric.finite_approx_of_totallyBounded hk _ (half_pos he)
  obtain ⟨n,hn⟩ := ((eventually_all_finite hs).mpr
    fun x _ => scalar_weak P x (half_pos he)).exists
  refine ⟨P.modes.scalar n,(P.split.2 n n).trans (ite_eq_left rfl),fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hh : ‖inL2 (scalarAxis P n)‖ = 1 := (scalar_orthonormal P).1 n
  have hb := abs_real_inner_le_norm (inL2 (scalarAxis P n)) (x-y)
  rw [hh,one_mul,inner_sub_right,← dist_eq_norm] at hb
  exact (norm_le_norm_sub_add ⟪inL2 (scalarAxis P n),x⟫_ℝ ⟪inL2 (scalarAxis P n),y⟫_ℝ).trans ((add_le_add
    (hb.trans (Metric.mem_ball.mp hxy).le) (hn y hy)).trans_eq (add_halves _))

end QG.Approximation
