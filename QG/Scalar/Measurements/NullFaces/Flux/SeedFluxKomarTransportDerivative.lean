import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet

/-! The vector derivative in the Komar density has one upper and one lower slot. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Scalar.Geometry.Gauge
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem komar_vector_coords (L : Four →L[ℝ] Four) (v : Four) :
    at4 (L v) = matrixOf L *ᵥ at4 v := by
  funext a
  rw [linear_expansion L v, ← coordinate_apply, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct, matrixOf_apply, coordinate_apply, mul_comm]

/-- Cancelling the derivative of the chart in the connection against the
derivative of the transported displacement retains both tensor slots. -/
theorem faceKomarVectorDerivative_pullMetric {f X Z : Four → Four} {g : Metric4} {p : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hgs : ∀ q, (g q)ᵀ = g q)
    (hX : DifferentiableAt ℝ X (f p)) (hZ : DifferentiableAt ℝ Z p)
    (hLink : (fun q => fderiv ℝ f q (Z q)) =ᶠ[𝓝 p] X ∘ f)
    (hJ : IsUnit (jacobian f p).det) (hG : IsUnit (g (f p)).det) :
    jacobian f p * Matrix.of (fun a i => faceVectorDerivative (pullMetric f g) Z i a p) =
      Matrix.of (fun a i => faceVectorDerivative g X i a (f p)) * jacobian f p := by
  let J := jacobian f
  let x := f p
  let XP := at4 (X x)
  let ZP := at4 (Z p)
  have hD : J p *ᵥ ZP = XP := (komar_vector_coords (fderiv ℝ f p) (Z p)).symm.trans
    (congrArg at4 hLink.eq_of_nhds)
  have hf₁ := (hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)) p
  have hJs := jacobian_smooth (n := 1) (by simpa using hf)
  have hJd (a b : Index) : DifferentiableAt ℝ (fun q => J q a b) p := by
    have hs : ContDiff ℝ (1 : ℕ∞) (fun q => J q a b) := hJs a b
    exact hs.differentiable (by decide) p
  have hZd (a : Index) : DifferentiableAt ℝ (fun q => at4 (Z q) a) p :=
    by simpa only [Function.comp_def,coordinate_apply] using (coordinate a).differentiableAt.comp p hZ
  have hXd (a : Index) : DifferentiableAt ℝ (fun q => at4 (X q) a) x :=
    by simpa only [Function.comp_def,coordinate_apply] using (coordinate a).differentiableAt.comp x hX
  have hCoord {Y : Four → Four} {q : Four} (hy : DifferentiableAt ℝ Y q) (a b : Index) :
      d4 (fun q => at4 (Y q) a) b q = jacobian Y q a b := by
    simpa only [Function.comp_def,coordinate_apply] using d4_coord hy a b
  have hChart (i : Index) :
      matrixD J i p *ᵥ ZP + J p *ᵥ (jacobian Z p).col i = (jacobian X x * J p).col i := by
    funext a
    have hFun : (fun q => ∑ b, J q a b * at4 (Z q) b) =ᶠ[𝓝 p]
        (fun q => at4 (X (f q)) a) := by
      filter_upwards [hLink] with q hq
      exact ((congrFun (komar_vector_coords (fderiv ℝ f q) (Z q)) a).symm).trans
        (congrArg (fun v => at4 v a) hq)
    have hd : d4 (fun q => ∑ b, J q a b * at4 (Z q) b) i p =
        d4 ((fun q => at4 (X q) a) ∘ f) i p := by
      change d4 (fun q => ∑ b, J q a b * at4 (Z q) b) i p = d4 (fun q => at4 (X (f q)) a) i p
      exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hFun.fderiv_eq
    have hSumDer :
        d4 (fun q => ∑ b, J q a b * at4 (Z q) b) i p =
          ∑ b, d4 (fun q => J q a b * at4 (Z q) b) i p :=
      d4_sum (f := fun b q => J q a b * at4 (Z q) b) Finset.univ
        (fun b _ => (hJd a b).mul (hZd b)) i
    rw [hSumDer, d4_chain (hXd a) hf₁] at hd
    simp_rw [fun b => d4_mul (hJd a b) (hZd b) i, hCoord hZ, hCoord hX, ← matrixD_apply,
      Finset.sum_add_distrib] at hd
    simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply,
      J, ZP, x, mul_comm] using hd
  let A := Matrix.of (fun a i => faceVectorDerivative (pullMetric f g) Z i a p)
  let B := Matrix.of (fun a i => faceVectorDerivative g X i a x)
  have hCol {Y : Four → Four} {q : Four} (hY : DifferentiableAt ℝ Y q) (k : Metric4) (i : Index) :
      (Matrix.of (fun a j => faceVectorDerivative k Y j a q)).col i =
        (jacobian Y q).col i + gamma k i q *ᵥ at4 (Y q) := by
    funext a
    change faceVectorDerivative k Y i a q = _
    simp only [faceVectorDerivative, Pi.add_apply, Matrix.col_apply, Matrix.mulVec, dotProduct, gamma_apply]
    rw [hCoord hY]
  change J p * A = B * J p
  ext a i
  have hSum : pullGamma f g i p *ᵥ XP =
      (Matrix.of (fun a j => (gamma g j x *ᵥ XP) a) * J p).col i := by
    funext k
    simp only [pullGamma, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hB : (B * J p).col i = (jacobian X x * J p).col i + pullGamma f g i p *ᵥ XP := by
    rw [hSum]
    have he : B = jacobian X x + Matrix.of (fun a j => (gamma g j x *ᵥ XP) a) := by
      ext a j
      exact congrFun (hCol hX g j) a
    rw [he, Matrix.add_mul]
    rfl
  change (J p * A).col i a = (B * J p).col i a
  rw [Matrix.col_mul_eq_mulVec_col, show A.col i = _ from hCol hZ (pullMetric f g) i,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, pullMetric_connection hf hg hgs i p hJ hG,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hD, hB]
  exact congrFun (by rw [← hChart i]; abel) a

end QG.Scalar.Laboratory
