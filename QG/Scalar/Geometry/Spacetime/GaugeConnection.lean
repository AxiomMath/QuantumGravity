import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! The Levi-Civita formula under a smooth coordinate pullback. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

def gamma (g : Metric4) (i : Index) (x : Four) : Tensor :=
  Matrix.of fun a j => connection g x a i j

@[simp] theorem gamma_apply (g : Metric4) (i : Index) (x : Four) (a j : Index) :
    gamma g i x a j = connection g x a i j := rfl

private def lower (g : Metric4) (i : Index) (x : Four) : Tensor :=
  Matrix.of fun a j => (matrixD g i x a j + matrixD g j x a i - matrixD g a x i j) / 2

private theorem gamma_eq (g : Metric4) (i : Index) (x : Four) :
    gamma g i x = (g x)⁻¹ * lower g i x := by
  ext a j
  simp only [gamma_apply, connection, Matrix.mul_apply, lower, Matrix.of_apply, matrixD_apply,
    mul_div_assoc, Finset.sum_div]

theorem gamma_smooth {g : Metric4} {n : ℕ} (hg : SmoothMatrix (n+1) g)
    (hn : ∀ x, (g x).det ≠ 0) (i : Index) : SmoothMatrix n (gamma g i) := by
  have hl : SmoothMatrix n (lower g i) := by
    intro a j
    change ContDiff ℝ n (fun x =>
      (matrixD g i x a j + matrixD g j x a i - matrixD g a x i j) / 2)
    exact (((hg.diff i a j).add (hg.diff j a i)).sub (hg.diff a i j)).div_const _
  rw [show gamma g i = (fun x => (g x)⁻¹ * lower g i x) from funext (gamma_eq g i)]
  exact ((hg.of_le (Nat.le_succ _)).inv hn).mul hl

private theorem metric_entry_symm {g : Metric4} (hs : ∀ x, (g x)ᵀ = g x)
    (a b : Index) : (fun x => g x a b) = fun x => g x b a := by
  funext x
  exact congrArg (fun M : Tensor => M b a) (hs x)

theorem gamma_torsion {g : Metric4} (hs : ∀ x, (g x)ᵀ = g x)
    (i j a : Index) (x : Four) : gamma g i x a j = gamma g j x a i := by
  simp only [gamma_apply, connection]
  rw [metric_entry_symm hs i j]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

private theorem lower_eq {g : Metric4} (i : Index) (x : Four) (h : IsUnit (g x).det) :
    g x * gamma g i x = lower g i x := by
  rw [gamma_eq, Matrix.mul_nonsing_inv_cancel_left _ _ h]

theorem gamma_compatible {g : Metric4} (hs : ∀ x, (g x)ᵀ = g x)
    (i : Index) (x : Four) (hn : IsUnit (g x).det) :
    matrixD g i x = (gamma g i x)ᵀ * g x + g x * gamma g i x := by
  have ht : (gamma g i x)ᵀ * g x = (g x * gamma g i x)ᵀ := by
    rw [Matrix.transpose_mul, hs x]
  rw [ht, lower_eq i x hn]
  ext a b
  have hd (k a b : Index) : matrixD g k x a b = matrixD g k x b a := by
    simp only [matrixD_apply, metric_entry_symm hs a b]
  simp only [lower, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [hd i b a, hd a b i, hd b i a]
  ring

theorem gamma_unique {g : Metric4} {x : Four} (hs : (g x)ᵀ = g x)
    (hn : IsUnit (g x).det) (F : Index → Tensor)
    (ht : ∀ i j a, F i a j = F j a i)
    (hc : ∀ i, matrixD g i x = (F i)ᵀ * g x + g x * F i) (i : Index) :
    F i = gamma g i x := by
  have hcomp (i a b : Index) : matrixD g i x a b =
      (g x * F i) b a + (g x * F i) a b := by
    have he : (F i)ᵀ * g x = (g x * F i)ᵀ := by rw [Matrix.transpose_mul, hs]
    rw [hc i, he, Matrix.add_apply, Matrix.transpose_apply]
  have htor (i j a : Index) : (g x * F i) a j = (g x * F j) a i := by
    simp only [Matrix.mul_apply, ht i j]
  have hl : g x * F i = lower g i x := by
    ext a b
    simp only [lower, Matrix.of_apply]
    rw [hcomp i a b, hcomp b a i, hcomp a i b, htor i b a,
      htor a b i, htor a i b]
    ring
  rw [gamma_eq, ← hl, Matrix.nonsing_inv_mul_cancel_left _ _ hn]

def pullMetric (u : Four → Four) (g : Metric4) (x : Four) : Tensor :=
  (jacobian u x)ᵀ * g (u x) * jacobian u x

theorem pullMetric_eq (u : Four → Four) (g : Metric4) (x : Four) :
    pullMetric u g x = Matrix.of fun i j =>
      metricPair (g (u x)) (fderiv ℝ u x (unit4 i)) (fderiv ℝ u x (unit4 j)) := by
  ext i j
  simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply, jacobian, matrixOf_apply,
    Matrix.of_apply, metricPair, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem pullMetric_symm {u : Four → Four} {g : Metric4}
    (hs : ∀ p, (g p)ᵀ = g p) (x : Four) :
    (pullMetric u g x)ᵀ = pullMetric u g x := by
  simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]

theorem pullMetric_isUnit {u : Four → Four} {g : Metric4} {x : Four}
    (hJ : IsUnit (jacobian u x).det) (hg : IsUnit (g (u x)).det) :
    IsUnit (pullMetric u g x).det := by
  simp only [pullMetric, Matrix.det_mul, Matrix.det_transpose]
  exact (hJ.mul hg).mul hJ

theorem pullMetric_smooth {n : ℕ} {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ (n+1 : ℕ) u) (hg : SmoothMatrix n g) :
    SmoothMatrix n (pullMetric u g) :=
  ((jacobian_smooth hu).transpose.mul (hg.comp (hu.of_le (by exact_mod_cast Nat.le_succ n)))).mul
    (jacobian_smooth hu)

def pullGamma (u : Four → Four) (g : Metric4) (i : Index) (x : Four) : Tensor :=
  ∑ a, jacobian u x a i • gamma g a (u x)

theorem pullGamma_smooth {n : ℕ} {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ (n+1 : ℕ) u) (hg : SmoothMatrix (n+1) g) (hn : ∀ x, (g x).det ≠ 0)
    (i : Index) : SmoothMatrix n (pullGamma u g i) := by
  intro a b
  simp only [pullGamma, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun k _ => (jacobian_smooth hu k i).mul
    ((gamma_smooth hg hn k a b).comp (hu.of_le (by exact_mod_cast Nat.le_succ n)))

private theorem chain_metric_compatible {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 1 u) (hg : SmoothMatrix 1 g) (hs : ∀ p, (g p)ᵀ = g p)
    (i : Index) (x : Four) (hn : IsUnit (g (u x)).det) :
    matrixD (g ∘ u) i x = (pullGamma u g i x)ᵀ * g (u x) + g (u x) * pullGamma u g i x := by
  rw [matrixD_chain hg hu, pullGamma, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [gamma_compatible hs a (u x) hn, smul_add, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul]

private theorem pullGamma_torsion {u : Four → Four} {g : Metric4}
    (hs : ∀ p, (g p)ᵀ = g p) (i j a : Index) (x : Four) :
    (pullGamma u g i x * jacobian u x) a j = (pullGamma u g j x * jacobian u x) a i := by
  simp only [pullGamma, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
    rw [gamma_torsion hs d b a (u x)]
    ring

theorem pullMetric_connection {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 2 u) (hg : SmoothMatrix 1 g) (hs : ∀ p, (g p)ᵀ = g p)
    (i : Index) (x : Four) (hJ : IsUnit (jacobian u x).det) (hn : IsUnit (g (u x)).det) :
    jacobian u x * gamma (pullMetric u g) i x =
      matrixD (jacobian u) i x + pullGamma u g i x * jacobian u x := by
  let J := jacobian u
  let Y (a : Index) := matrixD J a x + pullGamma u g a x * J x
  let F (a : Index) := (J x)⁻¹ * Y a
  have hF (a : Index) : J x * F a = Y a := Matrix.mul_nonsing_inv_cancel_left _ _ hJ
  have ht (i j a : Index) : F i a j = F j a i := by
    simp only [F, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Y, J, Matrix.add_apply, jacobian_mixed hu i j k x, pullGamma_torsion hs i j k x]
  have hc (a : Index) : matrixD (pullMetric u g) a x =
      (F a)ᵀ * pullMetric u g x + pullMetric u g x * F a := by
    have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have hJs : SmoothMatrix 1 J := jacobian_smooth (by simpa using hu)
    change matrixD (fun p => (J p)ᵀ * (g ∘ u) p * J p) a x = _
    rw [matrixD_mul (hJs.transpose.mul (hg.comp hu₁)) hJs,
      matrixD_mul hJs.transpose (hg.comp hu₁), matrixD_transpose,
      chain_metric_compatible hu₁ hg hs a x hn]
    change _ = (F a)ᵀ * ((J x)ᵀ * g (u x) * J x) + ((J x)ᵀ * g (u x) * J x) * F a
    have hleft : (F a)ᵀ * (J x)ᵀ = (Y a)ᵀ := by rw [← Matrix.transpose_mul, hF]
    have ha : (F a)ᵀ * ((J x)ᵀ * g (u x) * J x) = (Y a)ᵀ * g (u x) * J x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hleft]
    have hb : ((J x)ᵀ * g (u x) * J x) * F a = (J x)ᵀ * g (u x) * Y a := by
      rw [Matrix.mul_assoc ((J x)ᵀ * g (u x)), hF]
    rw [ha, hb]
    dsimp only [Y]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Function.comp_apply]
    noncomm_ring
  rw [← gamma_unique (pullMetric_symm hs x) (pullMetric_isUnit hJ hn) F ht hc i]
  exact hF i

end QG.Scalar.Geometry.Gauge
