import QG.ScalarModel.Causal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Spacetime coordinate derivatives and smooth Jacobians. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

def coordinate (i : Index) : Four →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ Space3)
    (fun a => (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) a).comp
      (ContinuousLinearMap.snd ℝ ℝ Space3)) i

@[simp] theorem coordinate_apply (i : Index) (x : Four) : coordinate i x = at4 x i := by
  refine Fin.cases ?_ (fun a => ?_) i <;> rfl

theorem unit_expansion (v : Four) : (∑ i, at4 v i • unit4 i) = v := by
  rw [Fin.sum_univ_succ]
  have hx : (∑ i : Axis, v.2 i • axis i) = v.2 := by
    have h (i j : Axis) : axis j i = if i = j then 1 else 0 := by
      simp [axis, PiLp.single_apply]
    ext i
    change (∑ j, v.2 j • axis j) i = v.2 i
    simp [h, WithLp.ofLp_sum, Finset.sum_apply, mul_ite]
  apply Prod.ext
  · simp [at4, unit4, Prod.fst_sum]
  · simpa [at4, unit4, Prod.snd_sum] using hx

theorem linear_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Four →L[ℝ] E) (v : Four) : L v = ∑ i, at4 v i • L (unit4 i) := by
  simp_rw [← map_smul]
  rw [← map_sum, unit_expansion]

def matrixOf (L : Four →L[ℝ] Four) : Tensor :=
  Matrix.of fun i j => at4 (L (unit4 j)) i

@[simp] theorem matrixOf_apply (L : Four →L[ℝ] Four) (i j : Index) :
    matrixOf L i j = at4 (L (unit4 j)) i := rfl

theorem matrixOf_comp (L M : Four →L[ℝ] Four) :
    matrixOf (L.comp M) = matrixOf L * matrixOf M := by
  ext i j
  change at4 (L (M (unit4 j))) i = _
  rw [linear_expansion L (M (unit4 j)), ← coordinate_apply]
  simp [Matrix.mul_apply, map_sum, map_smul, mul_comm]

@[simp] theorem matrixOf_id : matrixOf (ContinuousLinearMap.id ℝ Four) = 1 := by
  ext i j
  simp only [matrixOf_apply, ContinuousLinearMap.id_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  all_goals simp [at4, unit4, axis, PiLp.single_apply, eq_comm]

def jacobian (u : Four → Four) (x : Four) : Tensor :=
  matrixOf (fderiv ℝ u x)

theorem jacobian_inverse {u : Four ≃ Four} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 u.symm)
    (x : Four) : jacobian u.symm (u x) * jacobian u x = 1 := by
  have h := fderiv_comp x ((hv.differentiable one_ne_zero) (u x))
    ((hu.differentiable one_ne_zero) x)
  rw [show (u.symm ∘ u) = id from funext u.symm_apply_apply, fderiv_id] at h
  simp only [jacobian, ← matrixOf_comp, ← h, matrixOf_id]

theorem jacobian_isUnit {u : Four ≃ Four} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 u.symm)
    (x : Four) : IsUnit (jacobian u x).det :=
  Matrix.isUnit_det_of_left_inverse (jacobian_inverse hu hv x)

theorem d4_chain {f : Function4} {u : Four → Four} {x : Four}
    (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℝ u x) (i : Index) :
    d4 (f ∘ u) i x = ∑ a, jacobian u x a i * d4 f a (u x) := by
  rw [d4, fderiv_comp x hf hu]
  exact linear_expansion (fderiv ℝ f (u x)) (fderiv ℝ u x (unit4 i))

theorem d4_coord {u : Four → Four} {x : Four} (hu : DifferentiableAt ℝ u x) (a i : Index) :
    d4 (coordinate a ∘ u) i x = jacobian u x a i := by
  rw [d4, fderiv_comp x (coordinate a).differentiableAt hu, ContinuousLinearMap.fderiv]
  exact coordinate_apply _ _

theorem d4_smooth {f : Function4} {n : ℕ} (h : ContDiff ℝ (n+1 : ℕ) f) (i : Index) :
    ContDiff ℝ n (d4 f i) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem d4_comm {f : Function4} (h : ContDiff ℝ 2 f) (i j : Index) (x : Four) :
    d4 (d4 f i) j x = d4 (d4 f j) i x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hf := (hd.differentiable one_ne_zero) x
  have hsym := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  unfold d4
  simp [fderiv_clm_apply hf (differentiableAt_const _)]
  exact hsym _ _

theorem d4_sum {ι : Type*} (s : Finset ι) {f : ι → Function4} {x : Four}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Index) :
    d4 (fun p => ∑ a ∈ s, f a p) i x = ∑ a ∈ s, d4 (f a) i x := by
  simp only [d4, fderiv_fun_sum hf, _root_.sum_apply]

theorem d4_mul {f g : Function4} {x : Four} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Index) :
    d4 (fun p => f p * g p) i x = d4 f i x * g x + f x * d4 g i x := by
  simp [d4, fderiv_fun_mul hf hg, mul_comm, add_comm]

abbrev SmoothMatrix (n : ℕ) (f : Metric4) : Prop :=
  ∀ a b, ContDiff ℝ n (fun x => f x a b)

def matrixD (f : Metric4) (i : Index) (x : Four) : Tensor :=
  Matrix.of fun a b => d4 (fun p => f p a b) i x

@[simp] theorem matrixD_apply (f : Metric4) (i : Index) (x : Four) (a b : Index) :
    matrixD f i x a b = d4 (fun p => f p a b) i x := rfl

namespace SmoothMatrix

theorem of_contDiff {n : ℕ} {f : Metric4} (hf : ContDiff ℝ n f) : SmoothMatrix n f := by
  intro a b
  let F : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact F.toContinuousLinearMap.contDiff.comp hf

theorem of_le {n m : ℕ} {f : Metric4} (hf : SmoothMatrix n f) (h : m ≤ n) :
    SmoothMatrix m f := fun a b => (hf a b).of_le (by exact_mod_cast h)

theorem comp {n : ℕ} {f : Metric4} {u : Four → Four} (hf : SmoothMatrix n f)
    (hu : ContDiff ℝ n u) : SmoothMatrix n (f ∘ u) := fun a b => (hf a b).comp hu

theorem mul {n : ℕ} {A B : Metric4} (hA : SmoothMatrix n A) (hB : SmoothMatrix n B) :
    SmoothMatrix n (fun x => A x * B x) := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA a k).mul (hB k b)

theorem transpose {n : ℕ} {A : Metric4} (hA : SmoothMatrix n A) :
    SmoothMatrix n (fun x => (A x)ᵀ) := fun a b => hA b a

theorem add {n : ℕ} {A B : Metric4} (hA : SmoothMatrix n A) (hB : SmoothMatrix n B) :
    SmoothMatrix n (fun x => A x + B x) := fun a b => (hA a b).add (hB a b)

theorem sub {n : ℕ} {A B : Metric4} (hA : SmoothMatrix n A) (hB : SmoothMatrix n B) :
    SmoothMatrix n (fun x => A x - B x) := fun a b => (hA a b).sub (hB a b)

theorem diff {n : ℕ} {A : Metric4} (hA : SmoothMatrix (n+1) A) (i : Index) :
    SmoothMatrix n (matrixD A i) := fun a b => d4_smooth (hA a b) i

theorem det {n : ℕ} {A : Metric4} (hA : SmoothMatrix n A) : ContDiff ℝ n (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro s _
  apply contDiff_const.mul
  exact contDiff_prod fun a _ => hA (s a) a

theorem inv {n : ℕ} {A : Metric4} (hA : SmoothMatrix n A) (h : ∀ x, (A x).det ≠ 0) :
    SmoothMatrix n (fun x => (A x)⁻¹) := by
  intro a b
  have hR : SmoothMatrix n (fun x => (A x).updateRow b (Pi.single a 1)) := by
    intro i j
    by_cases hi : i = b
    · subst i
      simpa only [Matrix.updateRow_self] using
        (contDiff_const (c := (Pi.single a (1 : ℝ) : Index → ℝ) j))
    · simpa only [Matrix.updateRow_ne hi] using hA i j
  rw [show (fun x => (A x)⁻¹ a b) = fun x =>
      (A x).det⁻¹ * ((A x).updateRow b (Pi.single a 1)).det by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]]
  exact (hA.det.inv h).mul hR.det

end SmoothMatrix

theorem jacobian_smooth {n : ℕ} {u : Four → Four} (hu : ContDiff ℝ (n+1 : ℕ) u) :
    SmoothMatrix n (jacobian u) := by
  intro a i
  change ContDiff ℝ n (fun x => at4 (fderiv ℝ u x (unit4 i)) a)
  simp_rw [← coordinate_apply]
  exact (coordinate a).contDiff.comp ((hu.fderiv_right (by simp)).clm_apply contDiff_const)

theorem jacobian_mixed {u : Four → Four} (hu : ContDiff ℝ 2 u)
    (i j a : Index) (x : Four) :
    matrixD (jacobian u) i x a j = matrixD (jacobian u) j x a i := by
  have h (b : Index) : (fun p => jacobian u p a b) = d4 (coordinate a ∘ u) b := by
    funext p
    exact (d4_coord ((hu.differentiable two_ne_zero) p) a b).symm
  simp only [matrixD_apply, h]
  exact d4_comm ((coordinate a).contDiff.comp hu) j i x

theorem matrixD_mul {A B : Metric4} (hA : SmoothMatrix 1 A) (hB : SmoothMatrix 1 B)
    (i : Index) (x : Four) :
    matrixD (fun y => A y * B y) i x = matrixD A i x * B x + A x * matrixD B i x := by
  ext a b
  simp only [matrixD_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [d4_sum _ (f := fun k y => A y a k * B y k b)
    (fun k _ => ((hA a k).differentiable one_ne_zero x).mul ((hB k b).differentiable one_ne_zero x)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    d4_mul ((hA a k).differentiable one_ne_zero x) ((hB k b).differentiable one_ne_zero x) i

theorem matrixD_add {A B : Metric4} (hA : SmoothMatrix 1 A) (hB : SmoothMatrix 1 B)
    (i : Index) (x : Four) : matrixD (fun p => A p + B p) i x = matrixD A i x + matrixD B i x := by
  ext a b
  simp [d4, Matrix.add_apply,
    fderiv_fun_add ((hA a b).differentiable one_ne_zero x) ((hB a b).differentiable one_ne_zero x)]

@[simp] theorem matrixD_transpose (A : Metric4) (i : Index) (x : Four) :
    matrixD (fun p => (A p)ᵀ) i x = (matrixD A i x)ᵀ := rfl

theorem matrixD_comm {A : Metric4} (hA : SmoothMatrix 2 A) (i j : Index) (x : Four) :
    matrixD (matrixD A i) j x = matrixD (matrixD A j) i x := by
  ext a b
  exact d4_comm (hA a b) i j x

theorem matrixD_chain {A : Metric4} {u : Four → Four} (hA : SmoothMatrix 1 A)
    (hu : ContDiff ℝ 1 u) (i : Index) (x : Four) :
    matrixD (A ∘ u) i x = ∑ a, jacobian u x a i • matrixD A a (u x) := by
  ext a b
  rw [matrixD_apply, Matrix.sum_apply]
  change d4 ((fun p => A p a b) ∘ u) i x =
    ∑ k, jacobian u x k i * d4 (fun p => A p a b) k (u x)
  exact d4_chain ((hA a b).differentiable one_ne_zero (u x)) (hu.differentiable one_ne_zero x) i

end QG.Scalar.Geometry.Gauge
