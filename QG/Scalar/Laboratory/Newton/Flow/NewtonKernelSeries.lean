import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelEstimate

/-! Simultaneous sharp small-ball bounds and arbitrary fixed strong
derivative bounds for the finite physical Taylor sections. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The low-order price keeps the three powers of the actual radius t.
For the higher derivatives a fixed constant suffices. Both prices are
linear in any additional weight factor such as the reserve cap. -/
theorem newton_kernel_series {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ K > (0:ℝ), ∀ k : ℕ, ∃ D > (0:ℝ), ∀ {f : ℕ → E → ℝ}, NewtonIncrements 6 f →
      ∀ {M t : ℝ} {m : ℕ}, 0 ≤ M → 0 ≤ t → t ≤ r/12 →
      (∀ u, t ≤ u → u ≤ r → ∀ n x, ‖x‖ ≤ u →
        NewtonKernelPrice x (f n) (M*u^(m+2)) (M*u^(m+1)) (M*u^m)) →
      ∀ n x, ‖x‖ ≤ t →
        NewtonKernelJets 0 x (f n) (K*M*t^(m+2)) (K*M*t^(m+1)) (K*M*t^m) ∧
        NewtonKernelJets k x (f n) (D*M) (D*M) (D*M) := by
  obtain ⟨B,hB,zero⟩ := newton_kernel_zero
  let K := max 1 B
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,zero_lt_one.trans_le hK,fun k => ?_⟩
  obtain ⟨D,hD,est⟩ := newton_kernel_estimate hr k
  refine ⟨D,hD,?_⟩
  intro f h M t m hM ht htr hp n x hx
  have htr' : t ≤ r := htr.trans (by linarith only [hr])
  have high := est (by positivity) (by positivity) (by positivity) h (hp r htr' le_rfl) n x
    (hx.trans htr)
  have low := zero high (hp t le_rfl htr' n x hx) (by positivity)
  have large (j : ℕ) : D * (M*r^j) ≤ D*M :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM (pow_le_one₀ hr.le hr₁)) hD.le
  have small (j : ℕ) : M*t^j ≤ K*M*t^j :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM hK) (by positivity)
  refine ⟨low.mono (small _) ?_ (small _), high.mono (large _) (large _) (large _)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (by positivity)

end QG.Scalar.Laboratory
