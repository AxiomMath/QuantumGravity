import QG.Scalar.Geometry.Spacetime.GaugeConnection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Local differentiation of nonsingular spacetime matrices. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open Gauge (matrixD gamma)

private def entry (i j : Index) : Tensor →L[ℝ] ℝ :=
  ({ toFun := fun M => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private theorem entry_apply (i j : Index) (M : Tensor) : entry i j M = M i j := rfl

theorem contDiffAt_metric_iff {n : WithTop ℕ∞} {g : Metric4} {x : Four} :
    ContDiffAt ℝ n g x ↔ ∀ i j, ContDiffAt ℝ n (fun p => g p i j) x := by
  let e : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  calc
    _ ↔ ContDiffAt ℝ n (e ∘ g) x := e.comp_contDiffAt_iff.symm
    _ ↔ _ := contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

private theorem matrixD_eq {g : Metric4} {x : Four} (h : DifferentiableAt ℝ g x) (i : Index) :
    matrixD g i x = fderiv ℝ g x (unit4 i) := by
  ext a b
  have he := ((entry a b).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) he

theorem det_differentiable : Differentiable ℝ (fun M : Tensor => M.det) := by
  have h : ContDiff ℝ 1 (fun M : Tensor => M.det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun s _ => contDiff_const.mul
      (contDiff_prod fun i _ => (entry (s i) i).contDiff)
  exact h.differentiable one_ne_zero

private theorem det_affine_hasDerivAt (M D : Tensor) (hM : IsUnit M.det) :
    HasDerivAt (fun t : ℝ => (M + t • D).det)
      (M.det * (M⁻¹ * D).trace) 0 := by
  let B := M⁻¹ * D
  let P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C).det
  have hP (t : ℝ) : P.eval t = (1 + t • B).det := by
    change (Polynomial.evalRingHom t) _ = _
    rw [(Polynomial.evalRingHom t).map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul]
    change ((1 : Matrix Index Index (Polynomial ℝ)) i j).eval t +
      (Polynomial.X : Polynomial ℝ).eval t * (Polynomial.C (B i j)).eval t = _
    simp only [Matrix.one_apply, Polynomial.eval_X, Polynomial.eval_C]
    split <;> simp
  have hd : HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
    have h := P.hasDerivAt 0
    have htrace : P.derivative.eval 0 = B.trace := Matrix.derivative_det_one_add_X_smul B
    rw [htrace] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (hP t).symm)
  have hMD (t : ℝ) : M + t • D = M * (1 + t • B) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, show B = M⁻¹ * D from rfl,
      Matrix.mul_nonsing_inv_cancel_left _ _ hM]
  simpa only [hMD, Matrix.det_mul] using hd.const_mul M.det

theorem d4_det {g : Metric4} {x : Four} (hg : DifferentiableAt ℝ g x)
    (hn : IsUnit (g x).det) (i : Index) :
    d4 (fun p => (g p).det) i x = (g x).det * ((g x)⁻¹ * matrixD g i x).trace := by
  let D := matrixD g i x
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (g x)
  simp only [id_eq, one_smul] at h
  have hc := (det_differentiable (g x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hd := hc.unique (det_affine_hasDerivAt (g x) D hn)
  change (fderiv ℝ (fun M : Tensor => M.det) (g x)) D = _ at hd
  change (fderiv ℝ ((fun M : Tensor => M.det) ∘ g) x) (unit4 i) = _
  rw [fderiv_comp x (det_differentiable (g x)) hg, ContinuousLinearMap.comp_apply]
  exact (congrArg (fun A : Tensor => fderiv ℝ (fun M : Tensor => M.det) (g x) A)
    (matrixD_eq hg i).symm).trans hd

theorem matrix_inv_differentiableAt {g : Metric4} {x : Four} (hg : DifferentiableAt ℝ g x)
    (hn : IsUnit (g x).det) : DifferentiableAt ℝ (fun p => (g p)⁻¹) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hn
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hi := hi.comp x hg.hasFDerivAt
  exact (hi.congr_of_eventuallyEq (Eventually.of_forall fun p =>
    Matrix.nonsing_inv_eq_ringInverse (g p))).differentiableAt

theorem matrixD_inv {g : Metric4} {x : Four} (hg : DifferentiableAt ℝ g x)
    (hn : IsUnit (g x).det) (i : Index) :
    matrixD (fun p => (g p)⁻¹) i x = -((g x)⁻¹ * matrixD g i x * (g x)⁻¹) := by
  have hu : IsUnit (g x) := (Matrix.isUnit_iff_isUnit_det _).mpr hn
  obtain ⟨u, hu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hi := hi.comp x hg.hasFDerivAt
  have hi' := hi.congr_of_eventuallyEq (Eventually.of_forall fun p =>
    Matrix.nonsing_inv_eq_ringInverse (g p))
  calc
    _ = fderiv ℝ (fun p => (g p)⁻¹) x (unit4 i) := matrixD_eq hi'.differentiableAt i
    _ = _ := by
      have he := congrArg (fun L : Four →L[ℝ] Tensor => L (unit4 i)) hi'.fderiv
      change fderiv ℝ (fun p => (g p)⁻¹) x (unit4 i) =
        -((↑u⁻¹ : Tensor) * fderiv ℝ g x (unit4 i) * (↑u⁻¹ : Tensor)) at he
      simpa only [Matrix.coe_units_inv, hu, matrixD_eq hg] using he

theorem massElement_differentiableAt {g : Metric4} {x : Four}
    (hg : DifferentiableAt ℝ g x) (hn : (g x).det < 0) :
    DifferentiableAt ℝ (fun p => massElement (g p)) x :=
  (Real.hasDerivAt_sqrt (neg_ne_zero.mpr hn.ne)).differentiableAt.comp x
    ((det_differentiable (g x)).comp x hg).neg

theorem d4_massElement {g : Metric4} {x : Four} (hg : DifferentiableAt ℝ g x)
    (hn : (g x).det < 0) (i : Index) :
    d4 (fun p => massElement (g p)) i x =
      massElement (g x) * (((g x)⁻¹ * matrixD g i x).trace / 2) := by
  have ht := (det_differentiable (g x)).comp x hg
  have hx := (Real.hasDerivAt_sqrt (neg_ne_zero.mpr hn.ne)).hasFDerivAt.comp x ht.neg.hasFDerivAt
  have hs := Real.sq_sqrt (neg_nonneg.mpr hn.le)
  have hp := (Real.sqrt_pos_of_pos (neg_pos.mpr hn)).ne'
  have he := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hx.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, fderiv_neg] at he
  change d4 (fun p => massElement (g p)) i x =
    -d4 (fun p => (g p).det) i x * (1 / (2 * Real.sqrt (-(g x).det))) at he
  rw [he]
  rw [d4_det hg (isUnit_iff_ne_zero.mpr hn.ne)]
  unfold massElement
  field_simp
  linear_combination -(((g x)⁻¹ * matrixD g i x).trace) * hs

end QG.Scalar.Geometry.ADM
