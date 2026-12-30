import QG.Geometry.Constraints.ConnectionVariation

/-! The curvature contribution to A[n] in Volume I. Both covariant derivatives of the lapse
come from the two-metric identity. -/

noncomputable section
open Matrix
namespace QG.Geometry.CurvatureChange
open ScalarModel Hamiltonian

def load (g : Metric3) (N : Function3) (x : Space3) : Mat3 :=
  let B := (g x)⁻¹
  let H := hessian g N x
  N x • (raised B (Matrix.of (ricci3 g x)) - (scalar3 g x / 2) • B) +
    (dot3 B H • B - raised B H)

variable {h : ℝ → Metric3} {D : Mat3} {x : Space3}
  (hh : MatVariation (fun t => h t x) D) (hs : (h 0 x).IsSymm)
  (hu : 0 < (h 0 x).det)

include hh hs hu

theorem tensor_variation :
    let v := Real.sqrt (h 0 x).det
    let B := (h 0 x)⁻¹
    MatVariation (fun t => lapseTensor (h t) (h 0) x)
      (v • (dot3 B D • B - B * D * B)) := by
  have hr : HasDerivAt (fun t => ratio (h t) (h 0) x) (dot3 (h 0 x)⁻¹ D / 2) 0 := by
    have hv := (hh.volume hs hu).div_const (Real.sqrt (h 0 x).det)
    rwa [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hu).ne'] at hv
  intro v B i j
  have hd := ((hh.density hs hu).sub_const (densInv (h 0) x) i j).fun_add
    ((hr.sub_const 1).mul_const (densInv (h 0) x i j))
  convert hd using 1
  · rfl
  simp only [v, B, densInv, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

variable (hc : ConnectionVariation h x)
include hc

private theorem shift_deriv :
    let g := h 0
    let v := Real.sqrt (g x).det
    let B := (g x)⁻¹
    HasDerivAt (fun t => shiftCurv (h t) g x)
      (v * ((dot3 B D / 2) * scalar3 g x -
        dot3 (raised B (Matrix.of (ricci3 g x))) D)) 0 := by
  let R := Matrix.of (ricci3 (h 0) x)
  have hv := ((hh.density hs hu).sub_const (densInv (h 0) x)).dot_const R
  have hd := hv.fun_add (quadratic_deriv hh hs hu hc)
  rw [add_zero, dot3_scale, dot3_sub_left, dot3_scale, raised_pair hs.inv] at hd
  exact hd

private theorem zero_trace (N : Function3) :
    HasDerivAt (fun t => ∑ k, traceTerm (h t) (h 0) k x * partialD N k x) 0 0 := by
  apply zero_sum_deriv
  intro k
  simpa only [zero_mul] using (trace_deriv hh hs hu hc k).mul_const (partialD N k x)

set_option maxHeartbeats 400000 in
theorem difference_deriv (N : Function3) :
    HasDerivAt (fun t => difference (h t) (h 0) N x)
      (-(Real.sqrt (h 0 x).det) * dot3 (load (h 0) N x) D) 0 := by
  have hn := (tensor_variation hh hs hu).dot_const (hessian (h 0) N x)
  have hd := (((shift_deriv hh hs hu hc).const_mul (N x)).fun_sub hn).fun_add
    (zero_trace hh hs hu hc N)
  convert hd using 1
  · rfl
  simp only [load, dot3_add_left, dot3_sub_left, dot3_scale, raised_pair hs.inv]
  ring

end QG.Geometry.CurvatureChange
