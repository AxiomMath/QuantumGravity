import QG.Geometry.Constraints.Sources
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Entrywise differentiation and the volume derivative for the metric. -/

noncomputable section

namespace QG.Geometry
open ScalarModel

variable {I J K : Type*}

def matD (A : Space3 → Matrix I J ℝ) (i : Axis) (x : Space3) : Matrix I J ℝ :=
  Matrix.of fun a b => partialD (fun y => A y a b) i x

def MatSmooth (n : ℕ) (A : Space3 → Matrix I J ℝ) : Prop :=
  ∀ a b, ContDiff ℝ n (fun y => A y a b)

@[simp] theorem matD_apply (A : Space3 → Matrix I J ℝ) (i : Axis) (x : Space3) (a : I) (b : J) :
    matD A i x a b = partialD (fun y => A y a b) i x := rfl

namespace MatSmooth

variable {m n : ℕ} {A B : Space3 → Matrix I J ℝ}

theorem add (hA : MatSmooth n A) (hB : MatSmooth n B) :
    MatSmooth n (fun x => A x + B x) :=
  fun a b => (hA a b).add (hB a b)

theorem sub (hA : MatSmooth n A) (hB : MatSmooth n B) :
    MatSmooth n (fun x => A x - B x) :=
  fun a b => (hA a b).sub (hB a b)

theorem mul [Fintype J] {B : Space3 → Matrix J K ℝ} (hA : MatSmooth n A) (hB : MatSmooth n B) :
    MatSmooth n (fun x => A x * B x) := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hA a k).mul (hB k b)

theorem transpose (hA : MatSmooth n A) : MatSmooth n (fun x => (A x).transpose) :=
  fun a b => hA b a

theorem diff (hA : MatSmooth (n+1) A) (i : Axis) : MatSmooth n (matD A i) :=
  fun a b => partialD_smooth (hA a b) i

theorem of_le (hA : MatSmooth n A) (hmn : m ≤ n) : MatSmooth m A :=
  fun a b => (hA a b).of_le (by exact_mod_cast hmn)

theorem differentiable (hA : MatSmooth n A) (hn : 1 ≤ n) (a : I) (b : J) :
    Differentiable ℝ (fun x => A x a b) :=
  (hA.of_le hn a b).differentiable one_ne_zero

end MatSmooth

theorem matD_add {A B : Space3 → Matrix I J ℝ} (hA : MatSmooth 1 A) (hB : MatSmooth 1 B)
    (i : Axis) (x : Space3) : matD (fun y => A y + B y) i x = matD A i x + matD B i x := by
  ext a b
  simp only [matD_apply, Matrix.add_apply, partialD,
    fderiv_fun_add (hA.differentiable le_rfl a b x) (hB.differentiable le_rfl a b x),
    add_apply]

theorem matD_sub {A B : Space3 → Matrix I J ℝ} (hA : MatSmooth 1 A) (hB : MatSmooth 1 B)
    (i : Axis) (x : Space3) : matD (fun y => A y - B y) i x = matD A i x - matD B i x := by
  ext a b
  simp only [matD_apply, Matrix.sub_apply, partialD,
    fderiv_fun_sub (hA.differentiable le_rfl a b x) (hB.differentiable le_rfl a b x),
    sub_apply]

theorem matD_mul [Fintype J] {A : Space3 → Matrix I J ℝ} {B : Space3 → Matrix J K ℝ}
    (hA : MatSmooth 1 A) (hB : MatSmooth 1 B) (i : Axis) (x : Space3) :
    matD (fun y => A y * B y) i x = matD A i x * B x + A x * matD B i x := by
  ext a b
  simp only [matD_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [partialD_sum _ (f := fun k y => A y a k * B y k b)
    (fun k _ => (hA.differentiable le_rfl a k x).mul (hB.differentiable le_rfl k b x)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialD_mul (hA.differentiable le_rfl a k x) (hB.differentiable le_rfl k b x),
    mul_comm (B x k b), add_comm]

@[simp] theorem matD_transpose (A : Space3 → Matrix I J ℝ) (i : Axis) (x : Space3) :
    matD (fun y => (A y).transpose) i x = (matD A i x).transpose := rfl

@[simp] theorem matD_const (A : Matrix I J ℝ) (i : Axis) (x : Space3) :
    matD (fun _ => A) i x = 0 := by
  ext a b
  simp [partialD]

theorem matD_comm {A : Space3 → Matrix I J ℝ} (hA : MatSmooth 2 A)
    (i j : Axis) (x : Space3) : matD (matD A i) j x = matD (matD A j) i x := by
  ext a b
  exact congrFun (partialD_comm (hA a b) i j) x

private def detRows (I : Type*) [Fintype I] [DecidableEq I] :
    ContinuousMultilinearMap ℝ (fun _ : I => I → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

private theorem partialD_det_updateRow [Fintype I] [DecidableEq I]
    {A : Space3 → Matrix I I ℝ} (hA : MatSmooth 1 A) (i : Axis) (x : Space3) :
    DifferentiableAt ℝ (fun y => (A y).det) x ∧
      partialD (fun y => (A y).det) i x = ∑ k, ((A x).updateRow k (matD A i x k)).det := by
  let rowDeriv (k : I) : Space3 →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun b => fderiv ℝ (fun y => A y k b) x
  have hr (k : I) : HasFDerivAt (fun y => A y k) (rowDeriv k) x :=
    hasFDerivAt_pi.mpr fun b => (hA.differentiable le_rfl k b x).hasFDerivAt
  have hd := HasFDerivAt.multilinear_comp (f := detRows I) hr
  change HasFDerivAt (fun y => (A y).det) _ x at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [partialD, hd.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun k _ => rfl

private theorem det_updateRow_mul_inv [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ)
    (hu : IsUnit A.det) (k : I) : (A.updateRow k (B k)).det = (B * A⁻¹) k k * A.det := by
  have hprod : (B * A⁻¹) * A = B := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hrow : B k = ∑ j, (B * A⁻¹) k j • A j := by
    funext j
    calc
      B k j = ((B * A⁻¹) * A) k j := congrArg (fun M : Matrix I I ℝ => M k j) hprod.symm
      _ = (∑ l, (B * A⁻¹) k l • A l) j := by
        simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]

/-- Jacobi's formula for an invertible matrix field in a coordinate direction. -/
theorem partialD_det [Fintype I] [DecidableEq I] {A : Space3 → Matrix I I ℝ}
    (hA : MatSmooth 1 A) (i : Axis) (x : Space3) (hu : IsUnit (A x).det) :
    partialD (fun y => (A y).det) i x = (A x).det * (matD A i x * (A x)⁻¹).trace := by
  rw [(partialD_det_updateRow hA i x).2]
  simp only [det_updateRow_mul_inv _ _ hu, Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem christoffel_trace_eq {h : Metric3} (hs : ∀ x, (h x).IsSymm) (i : Axis) (x : Space3) :
    (∑ k, gamma3 h x k i k) = (matD h i x * (h x)⁻¹).trace / 2 := by
  have hentry (k : Axis) :
      (fun y => h y k i) = fun y => h y i k := funext fun y => (hs y).apply i k
  have hcancel : (∑ k, ∑ b, (h x)⁻¹ k b * partialD (fun y => h y b i) k x) =
      ∑ k, ∑ b, (h x)⁻¹ k b * partialD (fun y => h y i k) b x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by
      rw [(hs x).inv.apply k b, hentry]
  rw [Matrix.trace_mul_comm]
  simp only [gamma3, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, hcancel, add_sub_cancel_right, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, matD_apply]

theorem partialD_volume {h : Metric3} (hh : MatSmooth 1 h) (hs : ∀ x, (h x).IsSymm)
    (hp : ∀ x, 0 < (h x).det) (i : Axis) (x : Space3) :
    partialD (fun y => Real.sqrt (h y).det) i x =
      Real.sqrt (h x).det * ∑ k, gamma3 h x k i k := by
  have hdet := (partialD_det_updateRow hh i x).1.hasFDerivAt.sqrt (hp x).ne'
  rw [partialD, hdet.fderiv, smul_apply, smul_eq_mul]
  change (1 / (2 * Real.sqrt (h x).det)) * partialD (fun y => (h y).det) i x = _
  rw [partialD_det hh i x (isUnit_iff_ne_zero.mpr (hp x).ne'), christoffel_trace_eq hs i x]
  have hv : Real.sqrt (h x).det ≠ 0 := (Real.sqrt_pos.2 (hp x)).ne'
  field_simp [hv]
  rw [Real.sq_sqrt (hp x).le]

end QG.Geometry
