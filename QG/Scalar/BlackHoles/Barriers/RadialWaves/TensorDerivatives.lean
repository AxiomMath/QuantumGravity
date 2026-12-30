import QG.Scalar.BlackHoles.Barriers.RadialWaves.Green

/-! Surface pairings of the Cartesian gradient and Hessian of homogeneous harmonics. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Geometry MeasureTheory Metric

namespace QG.Scalar.Barriers

theorem partialD_homogeneous {l : ℕ} {f : Function3} (hf : ContDiff ℝ 1 f)
    (hh : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 1) * f x) (i : Axis) (a : ℝ) (x : Space3) :
    partialD f i (a • x) = a ^ l * partialD f i x := by
  have hc : Continuous (partialD f i) := (partialD_smooth (m := 0) hf i).continuous
  have he : (fun a : ℝ => partialD f i (a • x)) = fun a => a ^ l * partialD f i x := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      (hc.comp (continuous_id.smul continuous_const)) ((continuous_id.pow _).mul continuous_const)
    intro b hb
    have hne : b ≠ 0 := hb
    have hfun : (fun y => f (b • y)) = fun y => b ^ (l + 1) • f y := funext (hh b)
    have heq := congrArg (fun F : Function3 => fderiv ℝ F x (axis i)) hfun
    rw [fderiv_comp_smul, fderiv_fun_const_smul
      (hf.differentiable one_ne_zero x), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      pow_succ] at heq
    change partialD f i (b • x) = b ^ l * partialD f i x
    unfold partialD
    exact mul_left_cancel₀ hne (heq.trans (by ring))
  exact congrFun he a

theorem partialD_harmonic {f : Function3} (hf : ContDiff ℝ 3 f)
    (hf0 : grad2 f = 0) (i : Axis) : grad2 (partialD f i) = 0 := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have h : grad2 (partialD f i) = partialD (grad2 f) i := by
    funext x
    unfold grad2
    rw [partialD_sum _ (f := fun j => partialD (partialD f j) j)
      (fun j _ => ContDiff.differentiable
        (partialD_smooth (m := 1) (partialD_smooth (m := 2) hf j) j) one_ne_zero x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialD_comm h2 i j, partialD_comm (partialD_smooth (m := 2) hf j) i j]
  rw [h, hf0]
  funext x
  simp [partialD]

/-- Cartesian gradient contraction at a common point. -/
def gradientPair (f g : Function3) (x : Space3) : ℝ :=
  ∑ i, partialD f i x * partialD g i x

/-- Cartesian Hessian in the convention used by `sphereHess`. -/
def cartesianHessian (f : Function3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => partialD (partialD f i) j x

theorem cartesianHessian_symm {f : Function3} (hf : ContDiff ℝ 2 f) (x : Space3) :
    (cartesianHessian f x).transpose = cartesianHessian f x := by
  ext i j
  exact congrFun (partialD_comm hf j i) x

theorem cartesianHessian_trace {f : Function3} (hf0 : grad2 f = 0) (x : Space3) :
    (cartesianHessian f x).trace = 0 :=
  congrFun hf0 x

theorem cartesianHessian_radial {f : Function3} {l : ℕ} (hf : ContDiff ℝ 2 f)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 1) * f x) (x : Space3) (i : Axis) :
    ((cartesianHessian f x).mulVec (fun j => x j)) i = (l : ℝ) * partialD f i x := by
  have hd := (partialD_smooth (m := 1) hf i).differentiable one_ne_zero
  simpa [Matrix.mulVec, dotProduct, cartesianHessian, mul_comm] using congrFun
    (euler_homogeneous hd (fun a x => partialD_homogeneous (hf.of_le (by decide)) hfl i a x)) x

theorem gradientPair_contDiff {f g : Function3} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (gradientPair f g) :=
  ContDiff.sum fun i _ => (partialD_smooth (m := 1) hf i).mul (partialD_smooth (m := 1) hg i)

private theorem coord_partial_self (i : Axis) (x : Space3) :
    partialD (fun y : Space3 => y i) i x = 1 := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) x (axis i) = 1
  rw [ContinuousLinearMap.fderiv]
  change (axis i) i = 1
  simp [axis]

private theorem solid_to_ball_homogeneous {S : Function3} {d : ℕ} (hS : ContDiff ℝ 1 S)
    (hSh : ∀ (a : ℝ) x, S (a • x) = a ^ d * S x) :
    (∫ n : Angle, S n.val ∂solid) =
      ((d : ℝ) + 3) * ∫ x in ball (0 : Space3) 1, S x := by
  let v : Vector3 := fun i x => x i * S x
  have hcoord (i : Axis) : ContDiff ℝ 1 (fun x : Space3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hv : Current v := fun i => (hcoord i).mul hS
  have hdiv : divergence v = fun x => ((d : ℝ) + 3) * S x := by
    funext x
    unfold divergence v
    simp only [partialD_mul ((hcoord _).differentiable one_ne_zero x)
      (hS.differentiable one_ne_zero x), coord_partial_self, mul_one, Finset.sum_add_distrib]
    rw [congrFun (euler_homogeneous (hS.differentiable one_ne_zero) hSh) x]
    simp
    ring
  have hnormal (n : Angle) : normalComponent v 1 n = S n.val := by
    have hn : ∑ i, n.val i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp n.property, one_pow]
    simp only [normalComponent, v, one_smul, ← mul_assoc, ← Finset.sum_mul, ← pow_two]
    rw [hn, one_mul]
  calc
    (∫ n : Angle, S n.val ∂solid) = surfaceFlux v 1 := by
      simp [surfaceFlux, hnormal, solid, QG.Geometry.angular]
    _ = _ := by rw [← divergence_ball_local hv zero_lt_one, hdiv, integral_const_mul]

theorem solid_gradientPair {f g : Function3} {l k : ℕ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hg0 : grad2 g = 0)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 1) * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ (k + 1) * g x) :
    (∫ n : Angle, gradientPair f g n.val ∂solid) =
      ((l : ℝ) + k + 3) * ((k : ℝ) + 1) * ∫ n : Angle, f n.val * g n.val ∂solid := by
  let v : Vector3 := fun i x => f x * partialD g i x
  have hv : Current v := fun i =>
    (hf.of_le (by decide)).mul (partialD_smooth (m := 1) hg i)
  have hdiv : divergence v = gradientPair f g := by
    funext x
    unfold divergence v
    simp only [partialD_mul (hf.differentiable (by decide) x)
      ((partialD_smooth (m := 1) hg _).differentiable one_ne_zero x),
      Finset.sum_add_distrib, ← Finset.mul_sum, gradientPair]
    rw [show (∑ i, partialD (partialD g i) i x) = grad2 g x by rfl, hg0]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hnormal (n : Angle) : normalComponent v 1 n = ((k : ℝ) + 1) * (f n.val * g n.val) := by
    unfold normalComponent v
    simp only [one_smul]
    calc
      _ = f n.val * ∑ i, n.val i * partialD g i n.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [congrFun (euler_homogeneous (hg.differentiable (by decide)) hgk) n.val]
        push_cast
        ring
  have hgrad : ∀ (a : ℝ) x, gradientPair f g (a • x) = a ^ (l + k) * gradientPair f g x := by
    intro a x
    simp only [gradientPair, partialD_homogeneous (hf.of_le (by decide)) hfl,
      partialD_homogeneous (hg.of_le (by decide)) hgk, pow_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hball := divergence_ball_local hv zero_lt_one
  rw [hdiv] at hball
  simp only [surfaceFlux, one_pow, one_mul, hnormal, integral_const_mul] at hball
  change (∫ x in ball (0 : Space3) 1, gradientPair f g x) =
    ((k : ℝ) + 1) * ∫ n : Angle, f n.val * g n.val ∂solid at hball
  rw [solid_to_ball_homogeneous (gradientPair_contDiff hf hg) hgrad, hball]
  change ((↑(l + k) : ℝ) + 3) * (((k : ℝ) + 1) * _) = _
  push_cast
  ring

theorem solid_hessianPair {f g : Function3} {l k : ℕ} (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hg0 : grad2 g = 0)
    (hfl : ∀ (a : ℝ) x, f (a • x) = a ^ (l + 2) * f x)
    (hgk : ∀ (a : ℝ) x, g (a • x) = a ^ (k + 2) * g x) :
    (∫ n : Angle, dot3 (cartesianHessian f n.val) (cartesianHessian g n.val) ∂solid) =
      ((l : ℝ) + k + 3) * ((k : ℝ) + 1) * ∫ n : Angle, gradientPair f g n.val ∂solid := by
  let v (i : Axis) := partialD f i
  let u (i : Axis) := partialD g i
  have h2f (i : Axis) : ContDiff ℝ 2 (v i) := partialD_smooth (m := 2) hf i
  have h2g (i : Axis) : ContDiff ℝ 2 (u i) := partialD_smooth (m := 2) hg i
  have h1f (i : Axis) : ContDiff ℝ 1 f := hf.of_le (by decide)
  have h1g (i : Axis) : ContDiff ℝ 1 g := hg.of_le (by decide)
  have he (i : Axis) := solid_gradientPair (h2f i) (h2g i) (partialD_harmonic hg hg0 i)
    (partialD_homogeneous (h1f i) hfl i) (partialD_homogeneous (h1g i) hgk i)
  have hInt {F : Angle → ℝ} (hF : Continuous F) : Integrable F solid := by
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ n : Angle, ∑ i, gradientPair (v i) (u i) n.val ∂solid) = _
  have hIntG (i : Axis) : Integrable (fun n : Angle => gradientPair (v i) (u i) n.val) solid :=
    hInt ((gradientPair_contDiff (h2f i) (h2g i)).continuous.comp continuous_subtype_val)
  have hIntP (i : Axis) : Integrable (fun n : Angle => v i n.val * u i n.val) solid :=
    hInt (((h2f i).continuous.mul (h2g i).continuous).comp continuous_subtype_val)
  rw [integral_finsetSum Finset.univ (fun i _ => hIntG i)]
  simp_rw [he]
  rw [← Finset.mul_sum]
  congr 1
  exact (integral_finsetSum Finset.univ (fun i _ => hIntP i)).symm

end QG.Scalar.Barriers
