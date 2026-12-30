import QG.Scalar.Measurements.NullFaces.Flux.FaceCurrentAbsolute
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarTransportDerivative

/-! Pullback of the Komar potential, its fixed-chart variation and the cut density. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Scalar.Geometry.Gauge QG.Scalar.Fields
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private komar_vector_coords from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarTransportDerivative
open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation
open private affineMetric_pullMetric diffAt_of_smoothMatrix from QG.Scalar.Integration.Charts.CurrentCovariance

set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem komar_massElement_pull (J G : Tensor) :
    massElement (Jᵀ * G * J) = |J.det| * massElement G := by
  have hDet : -(Jᵀ * G * J).det = J.det^2 * (-G.det) := by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  unfold massElement
  rw [hDet,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem komarDensity_matrix (c : Constants) (g : Metric4) (X : Four → Four) (p : Four) :
    let A := Matrix.of (fun a i => faceVectorDerivative g X i a p)
    let U := A * (densityInv g p)ᵀ
    Matrix.of (fun a b => faceKomarDensity c g X a b p) = c.gamma⁻¹ • (U - Uᵀ) := by
  intro A U
  ext a b
  simp only [faceKomarDensity,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.transpose_apply,U,A,Matrix.mul_apply,Finset.sum_sub_distrib,mul_comm]

/-- The unvaried Komar potential is an antisymmetric two-index density. -/
theorem faceKomarDensity_pullMetric_abs (c : Constants) {f X Z : Four → Four}
    {g : Metric4} {p : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hgs : ∀ q, (g q)ᵀ = g q)
    (hX : DifferentiableAt ℝ X (f p)) (hZ : DifferentiableAt ℝ Z p)
    (hLink : (fun q => fderiv ℝ f q (Z q)) =ᶠ[𝓝 p] X ∘ f)
    (hJ : (jacobian f p).det ≠ 0) (hG : (g (f p)).det ≠ 0) :
    let J := jacobian f p
    let Q := Matrix.of (fun a b => faceKomarDensity c g X a b (f p))
    Matrix.of (fun a b => faceKomarDensity c (pullMetric f g) Z a b p) =
      |J.det| • (J⁻¹ * Q * J⁻¹ᵀ) := by
  intro J Q
  let x := f p
  let G := g x
  let A := Matrix.of (fun a i => faceVectorDerivative (pullMetric f g) Z i a p)
  let B := Matrix.of (fun a i => faceVectorDerivative g X i a x)
  let W := densityInv g x
  let WP := densityInv (pullMetric f g) p
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hA : A = J⁻¹ * B * J := by
    have hd : J * A = B * J := faceKomarVectorDerivative_pullMetric hf hg hgs hX hZ hLink hJu
      (isUnit_iff_ne_zero.mpr hG)
    rw [Matrix.mul_assoc, ← hd, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mul]
  have hW : WP = |J.det| • (J⁻¹ * W * J⁻¹ᵀ) := by
    change massElement (Jᵀ * G * J) • (Jᵀ * G * J)⁻¹ =
      |J.det| • (J⁻¹ * (massElement G • G⁻¹) * J⁻¹ᵀ)
    rw [komar_massElement_pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      Matrix.mul_smul, Matrix.smul_mul, mul_smul, Matrix.mul_assoc]
  have hTerm : A * WPᵀ = |J.det| • (J⁻¹ * (B * Wᵀ) * J⁻¹ᵀ) := by
    rw [hA,hW,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J J⁻¹,Matrix.mul_nonsing_inv _ hJu,Matrix.one_mul]
  rw [komarDensity_matrix, show Q = c.gamma⁻¹ • (B * Wᵀ - (B * Wᵀ)ᵀ) from komarDensity_matrix c g X x]
  change c.gamma⁻¹ • (A * WPᵀ - (A * WPᵀ)ᵀ) = _
  rw [hTerm]
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← smul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [smul_comm]

private theorem komarDensity_parameter_differentiable {c : Constants} {g m : Metric4}
    {X : Four → Four} {p : Four} (hg : SmoothMatrix 1 g) (hm : SmoothMatrix 1 m)
    (hms : (m p).IsSymm) (hG : (g p).det < 0) (a b : Index) :
    DifferentiableAt ℝ (fun t => faceKomarDensity c (affineMetric g m t) X a b p) 0 := by
  have hUnit := isUnit_iff_ne_zero.mpr hG.ne
  have hW (i j : Index) : DifferentiableAt ℝ (fun t => densityInv (affineMetric g m t) p i j) 0 := by
    simp only [densityInv,Matrix.smul_apply,smul_eq_mul,affineMetric]
    change DifferentiableAt ℝ
      ((fun t : ℝ => massElement (g p + t • m p)) * fun t => (g p + t • m p)⁻¹ i j) 0
    exact (massElement_ray (g p) (m p) hms hG).differentiableAt.mul
      (hasDerivAt_inverseMetric_entry (g p) (m p) hUnit i j).differentiableAt
  have hV (i j : Index) :
      DifferentiableAt ℝ (fun t => faceVectorDerivative (affineMetric g m t) X i j p) 0 := by
    unfold faceVectorDerivative
    have hConst : DifferentiableAt ℝ (fun _ : ℝ => d4 (fun q => at4 (X q) j) i p) 0 :=
      differentiableAt_const _
    exact hConst.add (DifferentiableAt.fun_sum fun k _ =>
      (hasDerivAt_connection_affine (fun a b => diffAt_of_smoothMatrix hg a b p)
        (fun a b => diffAt_of_smoothMatrix hm a b p) hUnit j i k).differentiableAt.mul_const _)
  unfold faceKomarDensity
  exact (DifferentiableAt.fun_sum fun k _ => ((hW b k).mul (hV k a)).sub ((hW a k).mul (hV k b))).const_mul _

private theorem komarVariation_pullMetric_abs (c : Constants) {f X Z : Four → Four}
    {g m : Metric4} {p : Four} (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hm : SmoothMatrix 1 m)
    (hgs : ∀ q, (g q)ᵀ = g q) (hms : ∀ q, (m q)ᵀ = m q)
    (hX : DifferentiableAt ℝ X (f p)) (hZ : DifferentiableAt ℝ Z p)
    (hLink : (fun q => fderiv ℝ f q (Z q)) =ᶠ[𝓝 p] X ∘ f)
    (hJ : (jacobian f p).det ≠ 0) (hG : (g (f p)).det < 0) :
    let J := jacobian f p
    let Q := Matrix.of (fun a b => faceKomarVariation c g m X a b (f p))
    Matrix.of (fun a b => faceKomarVariation c (pullMetric f g) (pullMetric f m) Z a b p) =
      |J.det| • (J⁻¹ * Q * J⁻¹ᵀ) := by
  intro J Q
  let x := f p
  let K (t : ℝ) (i j : Index) := faceKomarDensity c (affineMetric g m t) X i j x
  have hDet : ContinuousAt (fun t : ℝ => (affineMetric g m t x).det) 0 :=
    QG.Scalar.Geometry.ADM.det_differentiable.continuous.continuousAt.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  have hNeg : ∀ᶠ t in 𝓝 (0 : ℝ), (affineMetric g m t x).det < 0 :=
    hDet.eventually_lt continuousAt_const (by simpa only [affineMetric_zero] using hG)
  ext a b
  have hAff : (fun t => faceKomarDensity c (affineMetric (pullMetric f g) (pullMetric f m) t) Z a b p)
      =ᶠ[𝓝 0] fun t => |J.det| * ∑ j, (∑ i, J⁻¹ a i * K t i j) * J⁻¹ b j := by
    filter_upwards [hNeg] with t ht
    have hM : SmoothMatrix 1 (affineMetric g m t) :=
      fun i j => (hg i j).add (contDiff_const.mul (hm i j))
    have hSym (y : Four) : (affineMetric g m t y)ᵀ = affineMetric g m t y := by
      simp only [affineMetric,Matrix.transpose_add,Matrix.transpose_smul,hgs,hms]
    have h := faceKomarDensity_pullMetric_abs c hf hM hSym hX hZ hLink hJ ht.ne
    rw [affineMetric_pullMetric] at h
    simpa only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.transpose_apply,J,K,x] using congrArg (fun s : Tensor => s a b) h
  have hK (i j : Index) : DifferentiableAt ℝ (fun t => K t i j) 0 :=
    komarDensity_parameter_differentiable hg hm (hms x) hG i j
  have hRate : HasDerivAt (fun t => |J.det| * ∑ j, (∑ i, J⁻¹ a i * K t i j) * J⁻¹ b j)
      (|J.det| * ∑ j, (∑ i, J⁻¹ a i * deriv (fun t => K t i j) 0) * J⁻¹ b j) 0 :=
    (HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun i _ =>
      (hK i j).hasDerivAt.const_mul (J⁻¹ a i)).mul_const (J⁻¹ b j)).const_mul |J.det|
  simp only [faceKomarVariation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,Q]
  exact hAff.deriv_eq.trans hRate.deriv

/-- The fixed-chart variation and its boundary-flux contraction both
retain the two contravariant indices and the absolute volume factor. -/
theorem faceKomarCutDensity_pullMetric_abs (c : Constants) {f X Z : Four → Four}
    {g : Metric4} {φ : Function4} {v : Source} {p : Four}
    (hf : ContDiff ℝ 2 f) (hg : SmoothMatrix 1 g) (hv : SmoothMatrix 1 v.1)
    (hφ : ContDiff ℝ 1 φ) (hgs : ∀ q, (g q)ᵀ = g q) (hvs : ∀ q, (v.1 q)ᵀ = v.1 q)
    (hX : DifferentiableAt ℝ X (f p)) (hZ : DifferentiableAt ℝ Z p)
    (hLink : (fun q => fderiv ℝ f q (Z q)) =ᶠ[𝓝 p] X ∘ f)
    (hJ : (jacobian f p).det ≠ 0) (hG : (g (f p)).det < 0) :
    let J := jacobian f p
    let K := Matrix.of (fun a b => faceKomarCutDensity c g φ v X a b (f p))
    Matrix.of (fun a b => faceKomarCutDensity c (pullMetric f g) (φ ∘ f)
      (pullMetric f v.1,v.2 ∘ f) Z a b p) = |J.det| • (J⁻¹ * K * J⁻¹ᵀ) := by
  intro J K
  let x := f p
  let U := fun a => einsteinScalarBoundaryFlux c g φ v a x
  let UP := fun a => einsteinScalarBoundaryFlux c (pullMetric f g) (φ ∘ f)
      (pullMetric f v.1,v.2 ∘ f) a p
  let V := Matrix.of (fun a b => faceKomarVariation c g v.1 X a b x)
  let VP := Matrix.of (fun a b => faceKomarVariation c (pullMetric f g) (pullMetric f v.1) Z a b p)
  have hF : UP = |J.det| • (J⁻¹ *ᵥ U) := faceWard_boundaryFlux_pullMetric_abs c hf hg hv hφ hgs hvs hJ hG.ne
  have hV : VP = |J.det| • (J⁻¹ * V * J⁻¹ᵀ) :=
    komarVariation_pullMetric_abs c hf hg hv hgs hvs hX hZ hLink hJ hG
  have hD : at4 (Z p) = J⁻¹ *ᵥ at4 (X x) := by
    have he : J *ᵥ at4 (Z p) = at4 (X x) :=
      (komar_vector_coords (fderiv ℝ f p) (Z p)).symm.trans (congrArg at4 hLink.eq_of_nhds)
    rw [← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),Matrix.one_mulVec]
  have hKP : Matrix.of (fun a b => faceKomarCutDensity c (pullMetric f g) (φ ∘ f)
      (pullMetric f v.1,v.2 ∘ f) Z a b p) =
      VP + (vecMulVec (at4 (Z p)) UP - vecMulVec UP (at4 (Z p))) := by
    ext a b
    simp only [faceKomarCutDensity,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.vecMulVec_apply,VP, UP]
    ring
  have hK : K = V + (vecMulVec (at4 (X x)) U - vecMulVec U (at4 (X x))) := by
    ext a b
    simp only [K,faceKomarCutDensity,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.vecMulVec_apply,V,U]
    ring
  rw [hKP,hK,hV,hF,hD]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
    Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_add,smul_sub]

end QG.Scalar.Laboratory
