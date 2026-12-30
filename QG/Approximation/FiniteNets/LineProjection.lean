import QG.Approximation.Regulators.FiniteLines

/-! Finite line projections and the complementary error, with constants independent of rank. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {ι : Type} [Fintype ι] {v : ι → H.E} {x y : H.E}

theorem lineSum_mem (v : ι → H.E) (x : H.E) (c : ι → ℂ) :
    lineSum v c x ∈ Submodule.span ℂ (Set.range v) :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem lineSum_sub (v : ι → H.E) (c : ι → ℂ) (x y : H.E) :
    lineSum v c (x-y) = lineSum v c x - lineSum v c y := by
  simp [lineSum,mul_sub,sub_smul,Finset.sum_sub_distrib]

theorem lineSum_norm_sq (hv : Orthonormal ℂ v) (c : ι → ℂ) (x : H.E) :
    ‖lineSum v c x‖^2 = ∑ i, ‖c i * ⟪v i,x⟫_ℂ‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),lineSum,hv.inner_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← RCLike.inner_apply', inner_self_eq_norm_sq]

theorem lineSum_bound (hv : Orthonormal ℂ v) {C : ℝ} (hC : 0 ≤ C) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ C) (x : H.E) : ‖lineSum v c x‖ ≤ C * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [lineSum_norm_sq hv,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv.sum_inner_products_le (s := Finset.univ) x) (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,mul_pow]
  gcongr
  exact hc i

theorem lineSum_contract (hv : Orthonormal ℂ v) (x : H.E) : ‖lineSum v 1 x‖ ≤ ‖x‖ := by
  simpa using lineSum_bound hv zero_le_one (c := 1) (by simp) x

theorem lineSum_fixed (hv : Orthonormal ℂ v) {x : H.E}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) : lineSum v 1 x = x := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [lineSum_apply hv,Pi.one_apply,one_smul]
  | zero => simp [lineSum]
  | add x y _ _ ih ij =>
    rw [show lineSum v 1 (x+y) = lineSum v 1 x + lineSum v 1 y by
      simp [lineSum, add_smul, Finset.sum_add_distrib], ih,ij]
  | smul c x _ ih =>
    rw [show lineSum v 1 (c • x) = c • lineSum v 1 x by
      simp [lineSum, Finset.smul_sum,smul_smul], ih]

theorem lineSum_error (hv : Orthonormal ℂ v) (hy : y ∈ Submodule.span ℂ (Set.range v)) (x : H.E) :
    ‖lineSum v 1 x - x‖ ≤ 2 * ‖x-y‖ := by
  have h := lineSum_contract hv (x-y)
  rw [lineSum_sub, lineSum_fixed hv hy] at h
  rw [← sub_sub_sub_cancel_right _ _ y,two_mul]
  exact (norm_sub_le ..).trans (add_le_add h le_rfl)

end QG.Approximation
