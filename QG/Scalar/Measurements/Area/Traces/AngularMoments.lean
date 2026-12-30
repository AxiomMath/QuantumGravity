import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! Shifted zonal moments of the physical scalar harmonics. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory QG.Scalar.Barriers

open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-- The affine variable of the scalar plane wave on a ray from the marked tip. -/
def zonalCoordinate (e x : Space3) : ℝ := (1 + ⟪e, x⟫_ℝ)/2

theorem zonalCoordinate_mem (e n : Angle) : zonalCoordinate e.val n.val ∈ Icc (0 : ℝ) 1 := by
  have h := abs_real_inner_le_norm e.val n.val
  rw [mem_sphere_zero_iff_norm.mp e.property, mem_sphere_zero_iff_norm.mp n.property, mul_one,
    abs_le] at h
  unfold zonalCoordinate
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem zonalCoordinate_smooth (e : Space3) : ContDiff ℝ ∞ (zonalCoordinate e) := by
  exact (contDiff_const.add (innerSL ℝ e).contDiff).div_const _

private theorem zonalCoordinate_partial (e x : Space3) (i : Axis) :
    partialD (zonalCoordinate e) i x = e i / 2 := by
  have h : HasFDerivAt (zonalCoordinate e) ((1/2 : ℝ) • innerSL ℝ e) x := by
    have he : zonalCoordinate e = fun y => (2⁻¹ : ℝ) * (1 + ⟪e,y⟫_ℝ) := by
      funext y
      unfold zonalCoordinate
      ring
    rw [he, one_div]
    exact ((innerSL ℝ e).hasFDerivAt.const_add 1).const_mul (2⁻¹ : ℝ)
  rw [partialD, h.fderiv]
  simp [div_eq_mul_inv, axis, EuclideanSpace.inner_single_right, mul_comm]

private theorem zonalPower_partial (e x : Space3) (m : ℕ) (i : Axis) :
    partialD (fun y => zonalCoordinate e y ^ m) i x =
      (m : ℝ) * zonalCoordinate e x ^ (m-1) * (e i / 2) := by
  let v := zonalCoordinate e
  have h := (((zonalCoordinate_smooth e).differentiable (by simp) x).hasFDerivAt.pow m)
  rw [partialD, h.fderiv]
  simpa [v, zonalCoordinate_partial, partialD, smul_eq_mul, mul_assoc]
    using congrArg (fun z : ℝ => (m : ℝ) * v x ^ (m-1) * z) (zonalCoordinate_partial e x i)

private theorem zonalPower_partial₂ (e x : Space3) (m : ℕ) (i j : Axis) :
    partialD (partialD (fun y => zonalCoordinate e y ^ m) i) j x =
      (m : ℝ) * (↑(m-1 : ℕ) : ℝ) * zonalCoordinate e x ^ (m-1-1) * (e i / 2) * (e j / 2) := by
  have h : partialD (fun y => zonalCoordinate e y ^ m) i =
      fun y => ((m : ℝ) * (e i / 2)) * zonalCoordinate e y ^ (m-1) := by
    funext y
    rw [zonalPower_partial]
    ring
  rw [h, partialD_scale]
  dsimp only
  rw [zonalPower_partial]
  ring

private theorem zonalAngularLaplace (e : Space3) (he : ‖e‖ = 1) (n : Angle) (m : ℕ) :
    angularLaplace (fun y => zonalCoordinate e y ^ (m+1)) n.val =
      ((m+1 : ℕ) : ℝ) * ((m+2 : ℕ) : ℝ) * zonalCoordinate e n.val ^ (m+1) -
        ((m+1 : ℕ) : ℝ)^2 * zonalCoordinate e n.val ^ m := by
  let x := n.val
  let v := zonalCoordinate e x
  let u := ⟪e,x⟫_ℝ
  have hv : u = 2*v-1 := by dsimp [v, zonalCoordinate, u]; ring
  have hu : (∑ i : Axis, x i * e i) = u := by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply', conj_trivial, mul_comm]
  have he2 : (∑ i : Axis, e i^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  have hHalfSum : (∑ i : Axis, x i * (e i / 2)) = u/2 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hu]
  have hHalfSquares : (∑ i : Axis, (e i/2)*(e i/2)) = 1/4 := by
    simp_rw [show ∀ i : Axis, (e i/2)*(e i/2) = e i^2/4 by intro i; ring]
    rw [← Finset.sum_div, he2]
  let B := ((m+1 : ℕ) : ℝ) * (m : ℝ) * v ^ (m-1)
  let A := ((m+1 : ℕ) : ℝ) * v ^ m
  have hdd (i j : Axis) :
      partialD (partialD (fun y => zonalCoordinate e y ^ (m+1)) i) j x = B * (e i/2) * (e j/2) := by
    rw [zonalPower_partial₂, Nat.add_sub_cancel]
  have hd (i : Axis) : partialD (fun y => zonalCoordinate e y ^ (m+1)) i x = A * (e i/2) := by
    rw [zonalPower_partial, Nat.add_sub_cancel]
  have hD : (∑ i : Axis, ∑ j : Axis, x i * x j * (B * (e i/2) * (e j/2))) = B * (u/2)^2 := by
    calc
      _ = B * (∑ i : Axis, x i * (e i/2)) * (∑ j : Axis, x j * (e j/2)) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hHalfSum, pow_two, mul_assoc]
  have hTrace : (∑ i : Axis, B * (e i/2) * (e i/2)) = B/4 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hHalfSquares]
    ring
  have hEuler : (∑ i : Axis, x i * (A * (e i/2))) = A * (u/2) := by
    simp_rw [mul_left_comm (x _) A, ← Finset.mul_sum, hHalfSum]
  change angularLaplace (fun y => zonalCoordinate e y ^ (m+1)) x = _
  rw [angularLaplace, grad2]
  simp only [hdd, hd]
  rw [hD, hTrace, hEuler, hv]
  cases m with
  | zero => norm_num [A, B, v]; ring
  | succ m =>
    simp only [A, B, Nat.succ_sub_one, Nat.cast_succ, pow_succ v]
    simp only [show zonalCoordinate e n.val = v from rfl, pow_succ v]
    ring

/-- Harmonic coefficient of the shifted angular monomial on the actual
solid-angle measure. This recurrence contains the ordinary-ray order. -/
theorem zonalMoment_eigen_recurrence (e : Angle) {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {eigenvalue : ℝ} (hEigen : ∀ n : Angle, angularLaplace Y n.val = eigenvalue * Y n.val) (m : ℕ) :
    let I (r : ℕ) := ∫ n : Angle, Y n.val * zonalCoordinate e.val n.val ^ r ∂solid
    (((m+1 : ℕ) : ℝ) * ((m+2 : ℕ) : ℝ) - eigenvalue) * I (m+1) =
      ((m+1 : ℕ) : ℝ)^2 * I m := by
  intro I
  let v := zonalCoordinate e.val
  have hP := ((zonalCoordinate_smooth e.val).pow (m+1)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h := angularLaplace_solid_adjoint hY hP
  let A := ((m+1 : ℕ) : ℝ) * ((m+2 : ℕ) : ℝ)
  let B := ((m+1 : ℕ) : ℝ)^2
  have hL (n : Angle) : Y n.val * angularLaplace (fun y => v y^(m+1)) n.val =
      A * (Y n.val * v n.val ^ (m+1)) - B * (Y n.val * v n.val ^ m) := by
    rw [zonalAngularLaplace e.val (mem_sphere_zero_iff_norm.mp e.property) n m]
    dsimp [A, B, v]
    ring
  have hR (n : Angle) : angularLaplace Y n.val * v n.val^(m+1) =
      eigenvalue * (Y n.val * v n.val ^ (m+1)) := by rw [hEigen, mul_assoc]
  change (∫ n : Angle, Y n.val * angularLaplace (fun y => v y^(m+1)) n.val ∂solid) =
    ∫ n : Angle, angularLaplace Y n.val * v n.val^(m+1) ∂solid at h
  simp_rw [hL, hR] at h
  have hI (r : ℕ) : Integrable (fun n : Angle => Y n.val * v n.val ^ r) solid :=
    solid_continuous_integrable (hY.continuous.mul ((zonalCoordinate_smooth e.val).continuous.pow r))
  rw [integral_sub ((hI _).const_mul A) ((hI _).const_mul B), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  change (A-eigenvalue)*I (m+1) = B*I m
  linear_combination h

/-- The recurrence on the original normalized scalar harmonic. -/
theorem zonalMoment_recurrence (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (m : ℕ) :
    let I (r : ℕ) := ∫ n : Angle, modes.Y l i n.val * zonalCoordinate e.val n.val ^ r ∂solid
    (((m+1 : ℕ) : ℝ) * ((m+2 : ℕ) : ℝ) - (l : ℝ)*((l : ℝ)+1)) * I (m+1) =
      ((m+1 : ℕ) : ℝ)^2 * I m :=
  zonalMoment_eigen_recurrence e (modes.smooth l i 2) (fun n => angularLaplace_modes l i n.val) m

end QG.Scalar.Measurements.Area.Cone
