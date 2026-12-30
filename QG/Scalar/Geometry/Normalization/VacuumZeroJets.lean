import QG.Scalar.Geometry.Normalization.ScalarVacuumPrerequisites

/-! The polynomial vacuum equation forces the Hessian to vanish at
every zero of a nonnegative conformal field. -/

noncomputable section

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

open private partialD_add_at from QG.Geometry.Constraints.WeightedHessian

private theorem partialD_sub_of {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (fun y => f y - g y) i x = partialD f i x - partialD g i x := by
  unfold partialD
  rw [fderiv_fun_sub hf hg, _root_.sub_apply]

private theorem partialD₂_sub {f g : Function3} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (i j : Axis) (x : Space3) :
    partialD (partialD (fun y => f y - g y) i) j x =
      partialD (partialD f i) j x - partialD (partialD g i) j x := by
  rw [show partialD (fun y => f y - g y) i = fun y => partialD f i y - partialD g i y from
    funext fun y => partialD_sub_of (hf.differentiable (by decide) y)
      (hg.differentiable (by decide) y) i]
  exact partialD_sub_of ((partialD_smooth (m := 1) hf i).differentiable one_ne_zero x)
    ((partialD_smooth (m := 1) hg i).differentiable one_ne_zero x) j

private theorem partialD₂_mul {f g : Function3} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (i j : Axis) (x : Space3) :
    partialD (partialD (fun y => f y * g y) i) j x =
      f x * partialD (partialD g i) j x + partialD g i x * partialD f j x +
      (g x * partialD (partialD f i) j x + partialD f i x * partialD g j x) := by
  have hdf := hf.differentiable (by decide)
  have hdg := hg.differentiable (by decide)
  have hdf' := (partialD_smooth (m := 1) hf i).differentiable one_ne_zero x
  have hdg' := (partialD_smooth (m := 1) hg i).differentiable one_ne_zero x
  rw [show partialD (fun y => f y * g y) i =
    fun y => f y * partialD g i y + g y * partialD f i y from
    funext fun y => partialD_mul (hdf y) (hdg y) i]
  rw [partialD_add_at (g := fun y => f y * partialD g i y)
    (h := fun y => g y * partialD f i y) ((hdf x).mul hdg') ((hdg x).mul hdf'),
    partialD_mul (hdf x) hdg', partialD_mul (hdg x) hdf']

private theorem partialD₂_sum {f : Axis → Function3} (hf : ∀ k, ContDiff ℝ 2 (f k))
    (i j : Axis) (x : Space3) :
    partialD (partialD (fun y => ∑ k, f k y) i) j x =
      ∑ k, partialD (partialD (f k) i) j x := by
  rw [show partialD (fun y => ∑ k, f k y) i = fun y => ∑ k, partialD (f k) i y from
    funext fun y => partialD_sum Finset.univ (fun k _ => (hf k).differentiable (by decide) y) i]
  exact partialD_sum Finset.univ
    (fun k _ => (partialD_smooth (m := 1) (hf k) i).differentiable one_ne_zero x) j

/-- A (C^4) nonnegative conformal factor satisfying the scalar vacuum
polynomial has no nonzero quadratic term at any zero. -/
theorem partialD₂_eq_zero_of_vacuum_polynomial_zero {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {x : Space3} (hx : h x = 0) (i j : Axis) :
    partialD (partialD h i) j x = 0 := by
  let f (k : Axis) : Function3 := partialD h k
  let A : Mat3 := Matrix.of fun a b => partialD (f a) b x
  have h₀ : ContDiff ℝ 2 h := hh.of_le (by decide)
  have hf₃ (k : Axis) : ContDiff ℝ 3 (f k) := partialD_smooth (m := 3) hh k
  have hf (k : Axis) : ContDiff ℝ 2 (f k) := (hf₃ k).of_le (by decide)
  have hz (k : Axis) : f k x = 0 := partialD_zero_of_nonnegative_zero hn hx k
  have hSym (a b : Axis) : A a b = A b a := congrFun (partialD_comm h₀ a b) x
  have htr : A.trace = grad2 h x := rfl
  have hΔ : ContDiff ℝ 2 (grad2 h) :=
    ContDiff.sum fun k _ => partialD_smooth (m := 2) (hf₃ k) k
  have hpoly : (fun y => 3 * (∑ k, f k y * f k y) -
      4 * (h y * grad2 h y)) = (fun _ : Space3 => (0 : ℝ)) := by
    funext y
    simpa only [f, ← pow_two, ← mul_assoc] using he y
  have hsq (k : Axis) : ContDiff ℝ 2 (fun y => f k y * f k y) := (hf k).mul (hf k)
  have hDer (a b : Axis) : (3 : ℝ) * (A * A) a b = (2 * A.trace) * A a b := by
    have hd := congrArg (fun F : Function3 => partialD (partialD F a) b x) hpoly
    change partialD (partialD (fun y => 3 * (∑ k, f k y * f k y) -
      4 * (h y * grad2 h y)) a) b x = _ at hd
    have hF : ContDiff ℝ 2 (fun y => (3 : ℝ) * ∑ k, f k y * f k y) :=
      contDiff_const.mul (ContDiff.sum fun k _ => hsq k)
    have hG : ContDiff ℝ 2 (fun y => (4 : ℝ) * (h y * grad2 h y)) :=
      contDiff_const.mul (h₀.mul hΔ)
    rw [partialD₂_sub hF hG, partialD_scale, partialD_scale,
      partialD_scale, partialD_scale] at hd
    change 3 * partialD (partialD (fun y => ∑ k, f k y * f k y) a) b x -
      4 * partialD (partialD (fun y => h y * grad2 h y) a) b x = _ at hd
    rw [partialD₂_sum hsq, partialD₂_mul h₀ hΔ] at hd
    have hSq (k : Axis) : partialD (partialD (fun y => f k y * f k y) a) b x =
        2 * (A a k * A k b) := by
      rw [partialD₂_mul (hf k) (hf k)]
      simp only [hz, zero_mul, zero_add]
      change A k a * A k b + A k a * A k b = _
      rw [hSym k a, two_mul]
    have hΔ0 : partialD (partialD (fun _ : Space3 => (0 : ℝ)) a) b x = 0 := by
      have he₀ : partialD (fun _ : Space3 => (0 : ℝ)) a = 0 := by
        funext z
        simp [partialD]
      rw [he₀]
      simp [partialD]
    change _ - 4 * (h x * _ + _ * f b x + (grad2 h x * A a b + f a x * _)) = _ at hd
    simp only [hSq, ← Finset.mul_sum, hx, hz, zero_mul, mul_zero, zero_add, add_zero,
      hΔ0, ← htr] at hd
    simp only [Matrix.mul_apply]
    linarith only [hd]
  have hA : (3 : ℝ) • (A * A) = (2 * A.trace) • A := by
    ext a b
    exact hDer a b
  have hS : A.transpose = A := by
    ext a b
    exact hSym b a
  have hAz := quadratic_vacuum_hessian_eq_zero A hS hA
  exact congrFun (congrFun hAz i) j

end QG.Scalar.Geometry
