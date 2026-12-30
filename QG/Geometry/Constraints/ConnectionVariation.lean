import QG.Geometry.Constraints.StressAlgebra
import QG.Geometry.Constraints.LapseDifference

/-! The quadratic errors in the difference formula give zero first
variation at coincident metrics. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

theorem MatVariation.dot_const {h : ℝ → Mat3} {D : Mat3} (hh : MatVariation h D) (M : Mat3) :
    HasDerivAt (fun t => dot3 (h t) M) (dot3 D M) 0 :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hh i j).mul_const _

theorem MatVariation.sub_const {h : ℝ → Mat3} {D : Mat3} (hh : MatVariation h D) (M : Mat3) :
    MatVariation (fun t => h t - M) D :=
  fun i j => (hh i j).sub_const _

theorem zero_product_deriv {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t => f t * g t) 0 0 := by
  simpa only [hf0, hg0, zero_mul, mul_zero, add_zero] using
    hf.hasDerivAt.fun_mul hg.hasDerivAt

theorem zero_sum_deriv {f : Axis → ℝ → ℝ} (hf : ∀ i, HasDerivAt (f i) 0 0) :
    HasDerivAt (fun t => ∑ i, f i t) 0 0 := by
  simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum
    (u := Finset.univ) (fun i _ => hf i)

namespace CurvatureChange

def ConnectionVariation (h : ℝ → Metric3) (x : Space3) : Prop :=
  ∀ a i j, DifferentiableAt ℝ (fun t => gamma3 (h t) x a i j) 0

variable {h : ℝ → Metric3} {D : Mat3} {x : Space3}
  (hh : MatVariation (fun t => h t x) D) (hs : (h 0 x).IsSymm) (hu : 0 < (h 0 x).det)
  (hc : ConnectionVariation h x)

include hc in
theorem conn_diff (a i j : Axis) :
    DifferentiableAt ℝ (fun t => connection (h t) (h 0) x a i j) 0 :=
  (hc a i j).sub_const _

include hh hs hu hc

theorem quadratic_deriv :
    HasDerivAt (fun t => connBulk (densInv (h t) x) (connection (h t) (h 0) x)) 0 0 := by
  let W := fun a i j (t : ℝ) => connection (h t) (h 0) x a i j
  have hz (a i j : Axis) : W a i j 0 = 0 := sub_self _
  have hd (a i j b k l : Axis) :
      HasDerivAt (fun t => W a i j t * W b k l t) 0 0 :=
    zero_product_deriv (conn_diff hc a i j) (conn_diff hc b k l) (hz ..) (hz ..)
  let S := fun i j (t : ℝ) =>
    ∑ k, ∑ l, (W k j l t * W l i k t - W k k l t * W l i j t)
  have hS (i j : Axis) : HasDerivAt (S i j) 0 0 := by
    unfold S
    refine zero_sum_deriv fun k => zero_sum_deriv fun l => ?_
    simpa only [sub_zero] using (hd k j l l i k).fun_sub (hd k k l l i j)
  unfold connBulk
  refine zero_sum_deriv fun i => zero_sum_deriv fun j => ?_
  have he : S i j 0 = 0 := by simp only [S, hz, mul_zero, sub_zero, Finset.sum_const_zero]
  have hv := (hh.density hs hu i j).fun_mul (hS i j)
  rw [he, mul_zero, mul_zero, add_zero] at hv
  exact hv

theorem trace_deriv (k : Axis) :
    HasDerivAt (fun t => traceTerm (h t) (h 0) k x) 0 0 := by
  have hr : DifferentiableAt ℝ (fun t => ratio (h t) (h 0) x) 0 :=
    (hh.volume hs hu).differentiableAt.div_const _
  have hr₀ : ratio (h 0) (h 0) x = 1 := div_self (Real.sqrt_pos.mpr hu).ne'
  unfold traceTerm
  refine zero_sum_deriv fun i => zero_product_deriv ?_ ?_ ?_ ?_
  · exact (hh.density hs hu i k).differentiableAt.sub (hr.mul_const _)
  · exact DifferentiableAt.fun_sum fun j _ => conn_diff hc j i j
  · simp only [defect, hr₀, one_smul, sub_self, Matrix.zero_apply]
  · simp only [connection, sub_self, Finset.sum_const_zero]

end CurvatureChange
end QG.Geometry
