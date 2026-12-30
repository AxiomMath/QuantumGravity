import QG.ScalarModel.NullProfiles
import QG.Geometry.Constraints.FluxLimit
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Green's identity for homogeneous harmonic functions on the unit sphere. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Geometry

namespace QG.Scalar.Barriers

/-- The spatial derivative in the radial direction multiplies a homogeneous function
by its degree. -/
theorem euler_homogeneous {l : ℕ} {f : Function3} (hf : Differentiable ℝ f)
    (hhom : ∀ (a : ℝ) x, f (a • x) = a ^ l * f x) :
    (fun x => ∑ i, x i * partialD f i x) = fun x => (l : ℝ) * f x := by
  funext x
  have heuler := (hf x).hasFDerivAt.apply_self_eq_nsmul_of_homogeneous hhom
  calc
    (∑ i, x i * partialD f i x) = fderiv ℝ f x (∑ i, x i • axis i) := by
      simp only [map_sum, map_smul, smul_eq_mul, partialD]
    _ = (l : ℝ) * f x := by
      rw [axis_sum, heuler, nsmul_eq_mul]

private theorem divergence_mul_grad {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Space3) :
    divergence (fun i y => f y * partialD g i y) x =
      f x * grad2 g x + ∑ i, partialD g i x * partialD f i x := by
  have hd (i : Axis) := partialD_mul (hf.differentiable (by decide) x)
    ((partialD_smooth (m := 1) hg i).differentiable one_ne_zero x) i
  simp only [divergence, grad2, hd, Finset.sum_add_distrib, Finset.mul_sum]

/-- Smooth homogeneous harmonic functions of different degrees are orthogonal
for the solid-angle measure. -/
theorem solid_orthogonal {l k : ℕ} {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hf0 : grad2 f = 0) (hg0 : grad2 g = 0)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ l * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ k * g x) (hlk : l ≠ k) :
    (∫ n : Angle, f n.val * g n.val ∂solid) = 0 := by
  let u : Vector3 := fun i x => f x * partialD g i x
  let w : Vector3 := fun i x => g x * partialD f i x
  let v : Vector3 := u - w
  have hu : Current u := fun i => (hf.of_le (by decide)).mul (partialD_smooth (m := 1) hg i)
  have hw : Current w := fun i => (hg.of_le (by decide)).mul (partialD_smooth (m := 1) hf i)
  have hv : Current v := hu.sub hw
  have hdiv : divergence v = 0 := by
    funext x
    change divergence (u - w) x = 0
    rw [hu.div_sub hw]
    unfold u w
    rw [divergence_mul_grad hf hg, divergence_mul_grad hg hf, hf0, hg0]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hflux : surfaceFlux v 1 = 0 := by
    rw [← divergence_ball_local hv zero_lt_one, hdiv]
    simp
  have hnormal (n : Angle) :
      normalComponent v 1 n = ((k : ℝ) - l) * (f n.val * g n.val) := by
    unfold normalComponent
    simp only [one_smul, v, u, w, Pi.sub_apply]
    calc
      _ = f n.val * (∑ i, n.val i * partialD g i n.val) -
          g n.val * (∑ i, n.val i * partialD f i n.val) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [congrFun (euler_homogeneous (hg.differentiable (by decide)) hgk) n.val,
            congrFun (euler_homogeneous (hf.differentiable (by decide)) hfl) n.val]
        ring
  change (1 : ℝ) ^ 2 * (∫ n : Angle, normalComponent v 1 n ∂solid) = 0 at hflux
  simp only [one_pow, one_mul, hnormal, integral_const_mul] at hflux
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero
    (sub_ne_zero.mpr (by exact_mod_cast hlk.symm)) hflux

end QG.Scalar.Barriers
