import QG.Scalar.Geometry.Spacetime.GaugeConnection

/-! Curvature and Ricci covariance for the spacetime pullback. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

def curvature (C : Index → Metric4) (i j : Index) (x : Four) : Tensor :=
  matrixD (C j) i x - matrixD (C i) j x + C i x * C j x - C j x * C i x

theorem curvature_apply (g : Metric4) (i j : Index) (x : Four) (a b : Index) :
    curvature (gamma g) i j x a b = riemann g x a b i j := by
  simp only [curvature, riemann, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    matrixD_apply, gamma_apply, Finset.sum_sub_distrib]
  ring

private theorem matrixD_weighted_sum {w : Index → Function4} {A : Index → Metric4}
    (hw : ∀ a, ContDiff ℝ 1 (w a)) (hA : ∀ a, SmoothMatrix 1 (A a)) (i : Index) (x : Four) :
    matrixD (fun p => ∑ a, w a p • A a p) i x =
      ∑ a, (d4 (w a) i x • A a x + w a x • matrixD (A a) i x) := by
  ext b c
  simp only [matrixD_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [d4_sum _ (f := fun a p => w a p * A a p b c)
    (fun a _ => ((hw a).differentiable one_ne_zero x).mul ((hA a b c).differentiable one_ne_zero x))]
  exact Finset.sum_congr rfl fun a _ =>
    d4_mul ((hw a).differentiable one_ne_zero x) ((hA a b c).differentiable one_ne_zero x) i

private theorem pullGamma_extDiff {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 2 u) (hg : SmoothMatrix 2 g) (hn : ∀ p, (g p).det ≠ 0)
    (i j : Index) (x : Four) :
    matrixD (pullGamma u g j) i x - matrixD (pullGamma u g i) j x =
      ∑ a, ∑ b, (jacobian u x a i * jacobian u x b j) •
        (matrixD (gamma g b) a (u x) - matrixD (gamma g a) b (u x)) := by
  let J := jacobian u
  have hJs : SmoothMatrix 1 J := jacobian_smooth (by simpa using hu)
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hΓ (a : Index) : SmoothMatrix 1 (gamma g a) := gamma_smooth hg hn a
  have hchain (i j : Index) :
      matrixD (pullGamma u g j) i x =
        ∑ a, (matrixD J i x a j • gamma g a (u x) +
          J x a j • matrixD (gamma g a ∘ u) i x) := by
    exact matrixD_weighted_sum (fun a => hJs a j) (fun a => (hΓ a).comp hu₁) i x
  have hmixed (a : Index) : matrixD J i x a j = matrixD J j x a i :=
    jacobian_mixed hu i j a x
  have hcancel :
      matrixD (pullGamma u g j) i x - matrixD (pullGamma u g i) j x =
        (∑ a, J x a j • matrixD (gamma g a ∘ u) i x) -
          ∑ a, J x a i • matrixD (gamma g a ∘ u) j x := by
    rw [hchain i j, hchain j i, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [hmixed]; abel
  have hterm (i j : Index) :
      (∑ a, J x a j • matrixD (gamma g a ∘ u) i x) =
        ∑ a, ∑ b, (J x a i * J x b j) • matrixD (gamma g b) a (u x) := by
    simp_rw [matrixD_chain (hΓ _) hu₁, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change (J x b j * J x a i) • _ = _
      rw [mul_comm]
  have hswap :
      (∑ a, ∑ b, (J x a j * J x b i) • matrixD (gamma g b) a (u x)) =
        ∑ a, ∑ b, (J x a i * J x b j) • matrixD (gamma g a) b (u x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (J x b j)]
  rw [hcancel, hterm i j, hterm j i, hswap]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rfl

private theorem pullGamma_commutator (u : Four → Four) (g : Metric4)
    (i j : Index) (x : Four) :
    pullGamma u g i x * pullGamma u g j x - pullGamma u g j x * pullGamma u g i x =
      ∑ a, ∑ b, (jacobian u x a i * jacobian u x b j) •
        (gamma g a (u x) * gamma g b (u x) - gamma g b (u x) * gamma g a (u x)) := by
  let J := jacobian u x
  have hterm (i j : Index) :
      pullGamma u g i x * pullGamma u g j x =
        ∑ a, ∑ b, (J a i * J b j) • (gamma g a (u x) * gamma g b (u x)) := by
    simp only [pullGamma, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change (J b j * J a i) • _ = _
      rw [mul_comm]
  have hswap :
      (∑ a, ∑ b, (J a j * J b i) • (gamma g a (u x) * gamma g b (u x))) =
        ∑ a, ∑ b, (J a i * J b j) • (gamma g b (u x) * gamma g a (u x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm (J b j)]
  rw [hterm i j, hterm j i, hswap]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rfl

theorem pullGamma_curvature {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 2 u) (hg : SmoothMatrix 2 g) (hn : ∀ p, (g p).det ≠ 0)
    (i j : Index) (x : Four) :
    curvature (pullGamma u g) i j x =
      ∑ a, ∑ b, (jacobian u x a i * jacobian u x b j) • curvature (gamma g) a b (u x) := by
  unfold curvature
  rw [add_sub_assoc, pullGamma_extDiff hu hg hn, pullGamma_commutator, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [add_sub_assoc, smul_add]

private theorem curvature_connection_change
    {J : Metric4} {B F : Index → Metric4}
    (hJ : SmoothMatrix 2 J) (hB : ∀ a, SmoothMatrix 1 (B a)) (hF : ∀ a, SmoothMatrix 1 (F a))
    (he : ∀ a x, J x * F a x = matrixD J a x + B a x * J x)
    (i j : Index) (x : Four) :
    J x * curvature F i j x = curvature B i j x * J x := by
  have hJ₁ := hJ.of_le (show 1 ≤ 2 by decide)
  have hd (a b : Index) :
      J x * matrixD (F b) a x =
        matrixD (matrixD J b) a x + (matrixD (B b) a x * J x + B b x * matrixD J a x) -
          matrixD J a x * F b x := by
    have h := congrArg (fun p : Metric4 => matrixD p a x) (funext (he b))
    change matrixD (fun p => J p * F b p) a x =
      matrixD (fun p => matrixD J b p + B b p * J p) a x at h
    rw [matrixD_mul hJ₁ (hF b), matrixD_add (hJ.diff b) ((hB b).mul hJ₁),
      matrixD_mul (hB b) hJ₁] at h
    exact eq_sub_of_add_eq' h
  have hdiff (a : Index) : matrixD J a x = J x * F a x - B a x * J x :=
    eq_sub_of_add_eq (he a x).symm
  calc
    _ = J x * matrixD (F j) i x - J x * matrixD (F i) j x +
        (J x * F i x) * F j x - (J x * F j x) * F i x := by
      unfold curvature
      noncomm_ring
    _ = _ := by
      rw [hd i j, hd j i, matrixD_comm hJ j i x, he i x, he j x, hdiff i, hdiff j]
      unfold curvature
      noncomm_ring

private theorem pullMetric_curvature {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 3 u) (hg : SmoothMatrix 2 g) (hs : ∀ p, (g p)ᵀ = g p)
    (hJ : ∀ x, IsUnit (jacobian u x).det) (hn : ∀ x, IsUnit (g x).det)
    (i j : Index) (x : Four) :
    jacobian u x * curvature (gamma (pullMetric u g)) i j x =
      (∑ a, ∑ b, (jacobian u x a i * jacobian u x b j) • curvature (gamma g) a b (u x)) *
        jacobian u x := by
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hJ₂ : SmoothMatrix 2 (jacobian u) := jacobian_smooth (by simpa using hu)
  have hp : SmoothMatrix 2 (pullMetric u g) := pullMetric_smooth (by simpa using hu) hg
  have hgn (x : Four) : (g x).det ≠ 0 := (hn x).ne_zero
  have hpn (x : Four) : (pullMetric u g x).det ≠ 0 := (pullMetric_isUnit (hJ x) (hn (u x))).ne_zero
  rw [curvature_connection_change hJ₂ (fun a => pullGamma_smooth (by simpa using hu₂) hg hgn a)
    (fun a => gamma_smooth hp hpn a) (fun a x =>
      pullMetric_connection hu₂ (hg.of_le (by decide)) hs a x (hJ x) (hn (u x))),
    pullGamma_curvature hu₂ hg hgn]

private def curvatureEnd (g : Metric4) (J : Tensor) (i j : Index) (x : Four) : Tensor :=
  Matrix.of fun a k => ∑ b, ∑ d, J b j * J d i * curvature (gamma g) k b x a d

private theorem curvatureEnd_trace (g : Metric4) (J : Tensor) (i j : Index) (x : Four) :
    (curvatureEnd g J i j x).trace = (Jᵀ * ricci g x * J) i j := by
  simp only [curvatureEnd, Matrix.trace, Matrix.diag, Matrix.of_apply, curvature_apply,
    Matrix.mul_apply, Matrix.transpose_apply, ricci, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring

private def curvatureColumn (g : Metric4) (i j : Index) (x : Four) : Tensor :=
  Matrix.of fun a k => curvature (gamma g) k j x a i

private theorem curvatureColumn_trace (g : Metric4) (i j : Index) (x : Four) :
    (curvatureColumn g i j x).trace = ricci g x i j := by
  simp only [curvatureColumn, Matrix.trace, Matrix.diag, Matrix.of_apply, curvature_apply, ricci]

/-- Contract the local curvature transformation with the inverse
coordinate Jacobian to obtain the Ricci transformation. -/
theorem pullMetric_ricci_of_curvature (u : Four → Four) (g : Metric4) (x : Four)
    (hJ : IsUnit (jacobian u x).det)
    (hcurv : ∀ i j, jacobian u x * curvature (gamma (pullMetric u g)) i j x =
      (∑ a, ∑ b, (jacobian u x a i * jacobian u x b j) • curvature (gamma g) a b (u x)) *
        jacobian u x) :
    ricci (pullMetric u g) x = (jacobian u x)ᵀ * ricci g (u x) * jacobian u x := by
  let J := jacobian u x
  ext i j
  rw [← curvatureColumn_trace, ← curvatureEnd_trace]
  have hconj : J * curvatureColumn (pullMetric u g) i j x = curvatureEnd g J i j (u x) * J := by
    ext a k
    have he := congrArg (fun M : Tensor => M a i) (hcurv k j)
    change (J * curvature (gamma (pullMetric u g)) k j x) a i = _ at he
    simp only [curvatureColumn, Matrix.mul_apply, Matrix.of_apply]
    rw [show (∑ r, J a r * curvature (gamma (pullMetric u g)) k j x r i) =
      (J * curvature (gamma (pullMetric u g)) k j x) a i from rfl, he]
    simp only [curvatureEnd, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => by ring
  have h := congrArg (fun M : Tensor => J⁻¹ * M) hconj
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hJ] at h
  have hJI : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJ
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, hJI, Matrix.mul_one]

theorem pullMetric_ricci {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 3 u) (hg : SmoothMatrix 2 g) (hs : ∀ p, (g p)ᵀ = g p)
    (hJ : ∀ x, IsUnit (jacobian u x).det) (hn : ∀ x, IsUnit (g x).det) (x : Four) :
    ricci (pullMetric u g) x = (jacobian u x)ᵀ * ricci g (u x) * jacobian u x := by
  exact pullMetric_ricci_of_curvature u g x (hJ x)
    (fun i j => pullMetric_curvature hu hg hs hJ hn i j x)

end QG.Scalar.Geometry.Gauge
