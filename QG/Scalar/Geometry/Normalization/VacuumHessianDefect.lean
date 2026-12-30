import QG.Scalar.Geometry.Normalization.VacuumZeroJets

/-! The normalized Hessian obstruction follows by passing the
twice-differentiated polynomial equation at the rescaling centers. -/

noncomputable section

open scoped ContDiff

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

/-- The Hessian projection defect at an arbitrary point is given
exactly by the lower- and higher-jet terms. -/
theorem vacuum_hessian_defect {h : Function3} (hh : ContDiff ℝ 4 h)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (x : Space3) (a b : Axis) :
    let A : Mat3 := Matrix.of fun i j => partialD (partialD h i) j x
    3 * (A * A) a b - 2 * A.trace * A a b =
      2 * (h x * partialD (partialD (grad2 h) a) b x +
        partialD (grad2 h) a x * partialD h b x +
        partialD h a x * partialD (grad2 h) b x) -
      3 * ∑ i, partialD h i x * partialD (partialD (partialD h i) a) b x := by
  let f (k : Axis) : Function3 := partialD h k
  let A : Mat3 := Matrix.of fun i j => partialD (f i) j x
  have h₀ : ContDiff ℝ 2 h := hh.of_le (by decide)
  have hf₃ (k : Axis) : ContDiff ℝ 3 (f k) := partialD_smooth (m := 3) hh k
  have hf (k : Axis) : ContDiff ℝ 2 (f k) := (hf₃ k).of_le (by decide)
  have hSym (i j : Axis) : A i j = A j i := congrFun (partialD_comm h₀ i j) x
  have htr : A.trace = grad2 h x := rfl
  have hΔ : ContDiff ℝ 2 (grad2 h) :=
    ContDiff.sum fun k _ => partialD_smooth (m := 2) (hf₃ k) k
  have hpoly : (fun y => 3 * (∑ k, f k y * f k y) -
      4 * (h y * grad2 h y)) = (fun _ : Space3 => (0 : ℝ)) := by
    funext y
    simpa only [f, ← pow_two, ← mul_assoc] using he y
  have hsq (k : Axis) : ContDiff ℝ 2 (fun y => f k y * f k y) := (hf k).mul (hf k)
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
      2 * (A a k * A k b + f k x * partialD (partialD (f k) a) b x) := by
    rw [partialD₂_mul (hf k) (hf k)]
    change f k x * _ + A k a * A k b + (f k x * _ + A k a * A k b) = _
    rw [hSym k a]
    ring
  have hΔ0 : partialD (partialD (fun _ : Space3 => (0 : ℝ)) a) b x = 0 := by
    have he₀ : partialD (fun _ : Space3 => (0 : ℝ)) a = 0 := by
      funext z
      simp [partialD]
    rw [he₀]
    simp [partialD]
  change _ - 4 * (h x * _ + _ * f b x + (grad2 h x * A a b + f a x * _)) = _ at hd
  simp only [hSq, ← Finset.mul_sum, Finset.sum_add_distrib, hΔ0, ← htr] at hd
  change 3 * (A * A) a b - 2 * A.trace * A a b = _
  simp only [Matrix.mul_apply]
  change (_ : ℝ) = 2 * (h x * _ + _ * f b x + f a x * _) -
    3 * ∑ i, f i x * partialD (partialD (f i) a) b x
  linear_combination (1 / 2 : ℝ) * hd

end QG.Scalar.Geometry
