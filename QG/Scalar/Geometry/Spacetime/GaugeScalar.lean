import QG.Scalar.Geometry.Spacetime.GaugeConnection

/-! Scalar gradient and covariant Hessian under the spacetime pullback. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

theorem pullTensor_entry (J T : Tensor) (i j : Index) :
    (Jᵀ * T * J) i j = ∑ d, ∑ b, (J d j * J b i) * T b d := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring

def scalarGradientSquare (φ : Function4) (x : Four) : Tensor :=
  Matrix.of fun i j => d4 φ i x * d4 φ j x

theorem pullGradientSquare {u : Four → Four} {φ : Function4}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (x : Four) :
    scalarGradientSquare (φ ∘ u) x =
      (jacobian u x)ᵀ * scalarGradientSquare φ (u x) * jacobian u x := by
  ext i j
  rw [pullTensor_entry]
  simp only [scalarGradientSquare, Matrix.of_apply,
    d4_chain ((hφ.differentiable one_ne_zero) (u x)) ((hu.differentiable one_ne_zero) x),
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring

def scalarHessian (g : Metric4) (φ : Function4) (x : Four) : Tensor :=
  Matrix.of fun i j => d4 (d4 φ j) i x - ∑ a, gamma g i x a j * d4 φ a x

theorem box_eq_contract (g : Metric4) (φ : Function4) (x : Four) :
    box g φ x = contract (g x)⁻¹ (scalarHessian g φ x) := rfl

theorem pullScalarHessian {u : Four → Four} {g : Metric4} {φ : Function4}
    (hu : ContDiff ℝ 2 u) (hg : SmoothMatrix 1 g) (hφ : ContDiff ℝ 2 φ)
    (hs : ∀ p, (g p)ᵀ = g p) (x : Four)
    (hJ : IsUnit (jacobian u x).det) (hn : IsUnit (g (u x)).det) :
    scalarHessian (pullMetric u g) (φ ∘ u) x =
      (jacobian u x)ᵀ * scalarHessian g φ (u x) * jacobian u x := by
  let J := jacobian u
  let ψ := φ ∘ u
  have hJs : SmoothMatrix 1 J := jacobian_smooth (by simpa using hu)
  have hφs (a : Index) : ContDiff ℝ 1 (d4 φ a) := d4_smooth (by simpa using hφ) a
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have huD := hu₁.differentiable one_ne_zero
  have hφD := hφ.differentiable two_ne_zero
  have hgrad (i : Index) : d4 ψ i = fun p => ∑ a, J p a i * d4 φ a (u p) :=
    funext fun p => d4_chain (hφD (u p)) (huD p) i
  ext i j
  rw [pullTensor_entry]
  change d4 (d4 ψ j) i x - (∑ a, gamma (pullMetric u g) i x a j * d4 ψ a x) = _
  have hjet :
      d4 (d4 ψ j) i x =
        (∑ a, matrixD J i x a j * d4 φ a (u x)) +
          ∑ d, ∑ b, (J x d j * J x b i) * d4 (d4 φ d) b (u x) := by
    rw [hgrad j, d4_sum _ (f := fun a p => J p a j * d4 φ a (u p)) (fun a _ =>
      ((hJs a j).differentiable one_ne_zero x).mul
        (((hφs a).comp hu₁).differentiable one_ne_zero x)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      calc
        _ = matrixD J i x a j * d4 φ a (u x) + J x a j * d4 (d4 φ a ∘ u) i x :=
          d4_mul (f := fun p => J p a j) (g := d4 φ a ∘ u)
            ((hJs a j).differentiable one_ne_zero x)
            (((hφs a).comp hu₁).differentiable one_ne_zero x) i
        _ = _ := by
          rw [d4_chain ((hφs a).differentiable one_ne_zero (u x)) (huD x), Finset.mul_sum]
          exact congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm)
  have hγ :
      (∑ a, gamma (pullMetric u g) i x a j * d4 ψ a x) =
        (∑ a, matrixD J i x a j * d4 φ a (u x)) +
          ∑ d, ∑ b, (J x d j * J x b i) *
            (∑ a, gamma g b (u x) a d * d4 φ a (u x)) := by
    have hmul :
        (∑ a, gamma (pullMetric u g) i x a j * d4 ψ a x) =
          ∑ a, (J x * gamma (pullMetric u g) i x) a j * d4 φ a (u x) := by
      simp only [hgrad, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have htc : J x * gamma (pullMetric u g) i x =
        matrixD J i x + pullGamma u g i x * J x :=
      pullMetric_connection hu hg hs i x hJ hn
    rw [hmul, htc]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, pullGamma,
      Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    calc
      _ = ∑ b, ∑ d, ∑ a, jacobian u x b i * gamma g b (u x) a d * J x d j * d4 φ a (u x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
      _ = ∑ d, ∑ b, ∑ a, jacobian u x b i * gamma g b (u x) a d * J x d j * d4 φ a (u x) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => by dsimp only [J]; ring
  rw [hjet, hγ, add_sub_add_left_eq_sub]
  simp only [scalarHessian, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  rfl

end QG.Scalar.Geometry.Gauge
