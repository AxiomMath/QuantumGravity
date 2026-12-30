import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSmoothTensorCore
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane

/-! Canonical polar expansion of projected constant Cartesian tensors. -/

noncomputable section
open Filter MeasureTheory Set Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private TensorEntries matrixEntries tensorField tensorFieldLp from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval
open private symmetrizeMatrix symmetrizeMatrix_symm focusingTensorMatrix_matrixEntries
  matrixEntries_focusingTensorMatrix from QG.Scalar.Measurements.Area.Focusing.AreaFocusingTensorProjection
open private tensorMode tensorMode_entry_continuous from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private smoothTensorToLp restrictSmoothTensor from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSmoothTensorCore
open private project_mul_self project_trace from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

local instance focusingConstantSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance focusingConstantCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private def quadraticPolynomial (A : Mat3) : CartesianPolynomial :=
  ∑ i : Axis, ∑ j : Axis, MvPolynomial.C (A i j / 2) * MvPolynomial.X i * MvPolynomial.X j

private theorem quadraticPolynomial_homogeneous (A : Mat3) :
    (quadraticPolynomial A).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact ((isHomogeneous_X ℝ i).C_mul _).mul (isHomogeneous_X ℝ j)

private theorem quadraticPolynomial_hessian {A : Mat3} (hA : A.IsSymm) (x : Space3) :
    cartesianHessian (polynomialFunction (quadraticPolynomial A)) x = A := by
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  have h20 : A 2 0 = A 0 2 := hA.apply 0 2
  have h21 : A 2 1 = A 1 2 := hA.apply 1 2
  ext i j
  simp only [cartesianHessian,Matrix.of_apply,partialD_polynomialFunction]
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPolynomial,polynomialFunction,Fin.sum_univ_three,
      h10,h20,h21]

private def harmonicQuadratic (A : Mat3) (hA : A.IsSymm) (hTr : A.trace = 0) :
    HarmonicPolynomial 2 := by
  refine ⟨⟨quadraticPolynomial A,quadraticPolynomial_homogeneous A⟩,?_⟩
  apply Subtype.ext
  change polynomialLaplacian (quadraticPolynomial A) = 0
  apply polynomialFunction_injective
  rw [← grad2_polynomialFunction,polynomialFunction_zero]
  funext x
  change (cartesianHessian (polynomialFunction (quadraticPolynomial A)) x).trace = 0
  rw [quadraticPolynomial_hessian hA x,hTr]

private def polynomialHessian (n : Space3) : CartesianPolynomial →ₗ[ℝ] Mat3 where
  toFun P := cartesianHessian (polynomialFunction P) n
  map_add' P Q := by
    ext i j
    simp only [cartesianHessian,Matrix.of_apply,Matrix.add_apply,
      partialD_polynomialFunction]
    simp
  map_smul' r P := by
    ext i j
    simp only [cartesianHessian,Matrix.of_apply,Matrix.smul_apply,
      partialD_polynomialFunction]
    simp

private def tensorProjectionLinear (n : Space3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun := TTproject n
  map_add' A B := by
    simp only [TTproject,mul_add,add_mul,trace_add,add_div,add_smul]
    abel
  map_smul' r A := by
    let P := Project n
    change P * (r • A) * P - ((P * (r • A)).trace / 2) • P =
      r • (P * A * P - ((P * A).trace / 2) • P)
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_sub,smul_smul]
    congr 1
    rw [smul_eq_mul,mul_div_assoc]

private theorem harmonicPolynomial_hessian_sum {l : ℕ} (P : HarmonicPolynomial l) (n : Space3) :
    sphereHess (harmonicFunction P) n =
      ∑ j : Fin (2*l+1), (normalizedHarmonicBasis l).repr P j • sphereHess (modes.Y l j) n := by
  let F : HarmonicPolynomial l →ₗ[ℝ] Mat3 := (tensorProjectionLinear n).comp
    ((polynomialHessian n).comp
      ((homogeneousSubmodule Axis ℝ l).subtype.comp (homogeneousLaplacian l).ker.subtype))
  have h := congrArg F ((normalizedHarmonicBasis l).sum_repr P)
  simp only [map_sum,map_smul] at h
  exact h.symm

private theorem ttproject_one_on_angle (n : Angle) : TTproject n.val 1 = 0 := by
  have hn := mem_sphere_zero_iff_norm.mp n.property
  simp [TTproject,project_mul_self n.val hn,project_trace n.val hn]

private theorem polarQuadrupole_tensorHarmonic (j : Fin 5) (n : Space3) :
    tensorHarmonic modes (polarQuadrupoleMode j) n =
      Real.sqrt (1 / 12) • sphereHess (modes.Y 2 j) n := by
  have h : (2 : ℝ) / (angular (polarQuadrupoleMode j) * (angular (polarQuadrupoleMode j) - 2)) =
      1/12 := by norm_num [angular,polarQuadrupoleMode]
  change Real.sqrt (2 / (angular (polarQuadrupoleMode j) * (angular (polarQuadrupoleMode j) - 2))) •
    sphereHess (modes.Y 2 j) n = _
  rw [h]

/-- The literal pointwise projection of any constant matrix has an exact
finite expansion in the five canonical polar quadrupoles. -/
theorem focusingTensorProjectPoint_const_polarQuadrupole (u : TensorEntries) :
    ∃ q : Fin 5 → ℝ, ∀ n : Angle,
      focusingTensorMatrix (focusingTensorProjectPoint n u) =
        ∑ j : Fin 5, q j • tensorHarmonic modes (polarQuadrupoleMode j) n.val := by
  let A := symmetrizeMatrix (focusingTensorMatrix u)
  let B := A - (A.trace / 3) • (1 : Mat3)
  have hA : A.IsSymm := symmetrizeMatrix_symm _
  have hB : B.IsSymm := by
    change Bᵀ = B
    simp only [B,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,hA.eq]
  have hTr : B.trace = 0 := by
    simp [B,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Axis]
  let P := harmonicQuadratic B hB hTr
  let s := Real.sqrt (1 / 12)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun j => ((normalizedHarmonicBasis 2).repr P j) / s,fun n => ?_⟩
  have hProj : TTproject n.val B = TTproject n.val A := by
    change tensorProjectionLinear n.val B = tensorProjectionLinear n.val A
    simp [B,map_sub,map_smul,show tensorProjectionLinear n.val 1 = 0 from ttproject_one_on_angle n]
  have hHess : sphereHess (harmonicFunction P) n.val = TTproject n.val B := by
    change TTproject n.val (cartesianHessian (polynomialFunction (quadraticPolynomial B)) n.val) = _
    rw [quadraticPolynomial_hessian hB]
  rw [focusingTensorProjectPoint,focusingTensorMatrix_matrixEntries]
  change TTproject n.val A = _
  rw [← hProj,← hHess,harmonicPolynomial_hessian_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [polarQuadrupole_tensorHarmonic,smul_smul]
  change ((normalizedHarmonicBasis 2).repr P j) • _ =
    ((normalizedHarmonicBasis 2).repr P j / s * s) • _
  rw [div_mul_cancel₀ _ hs]

private def matrixEntriesLinear : Mat3 →ₗ[ℝ] TensorEntries where
  toFun := matrixEntries
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private theorem focusingTensorModeLp_polar_ae {j : ModeIndex} (hj : j.type = .polar) :
    (↑(focusingTensorModeLp modes j : Lp TensorEntries 2 solid) : Angle → TensorEntries)
      =ᵐ[solid] fun n => matrixEntries (tensorHarmonic modes j n.val) := by
  have hs : j.type ≠ .scalar := by rw [hj]; decide
  have h := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid
    (tensorField (tensorMode modes j) (tensorMode_entry_continuous modes j))
  refine h.mono fun n hn => ?_
  exact hn.trans (show matrixEntries (tensorMode modes j n) =
    matrixEntries (tensorHarmonic modes j n.val) by simp [tensorMode,hs])

private theorem projectedConstant_ae (u : TensorEntries) :
    (↑(focusingSmoothProjectedTensor (fun _ => u) contDiff_const : Lp TensorEntries 2 solid) :
      Angle → TensorEntries) =ᵐ[solid] fun n => focusingTensorProjectPoint n u := by
  let f := restrictSmoothTensor (fun _ => u) contDiff_const
  change (focusingTensorProjectLp (ContinuousMap.toLp 2 solid ℝ f) : Angle → TensorEntries) =ᵐ[solid] _
  filter_upwards [focusingTensorProjectLp_ae (ContinuousMap.toLp 2 solid ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) solid f] with n hp hf
  rw [hp,hf]
  rfl

/-- The solid-angle class of a projected constant is the same finite linear
combination in the existing focusing tensor subspace. -/
theorem focusingSmoothProjectedTensor_const_polarQuadrupole (u : TensorEntries) :
    ∃ q : Fin 5 → ℝ,
      focusingSmoothProjectedTensor (fun _ => u) contDiff_const =
        ∑ j : Fin 5, q j • focusingTensorModeLp modes (polarQuadrupoleMode j) := by
  obtain ⟨q,hq⟩ := focusingTensorProjectPoint_const_polarQuadrupole u
  let m (j : Fin 5) := (focusingTensorModeLp modes (polarQuadrupoleMode j) : Lp TensorEntries 2 solid)
  have hReads : ∀ᵐ n ∂solid, ∀ j : Fin 5,
      (q j • m j) n = q j • matrixEntries (tensorHarmonic modes (polarQuadrupoleMode j) n.val) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_smul (q j) (m j),focusingTensorModeLp_polar_ae
      (j := polarQuadrupoleMode j) rfl] with n hS hM
    exact hS.trans (congrArg (q j • ·) hM)
  refine ⟨q,Subtype.ext ?_⟩
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  apply Lp.ext
  filter_upwards [projectedConstant_ae u,Lp.coeFn_finsetSum Finset.univ (fun j => q j • m j),
    hReads] with n hP hSum hR
  change _ = (∑ j : Fin 5, q j • m j) n
  rw [hP,hSum,Finset.sum_apply]
  simp_rw [hR]
  rw [← matrixEntries_focusingTensorMatrix (focusingTensorProjectPoint n u),hq n]
  change matrixEntriesLinear (∑ j, q j • tensorHarmonic modes (polarQuadrupoleMode j) n.val) = _
  simp only [map_sum,map_smul]
  rfl

/-- Every degree-zero input in the countable completeness reduction is in
the exact finite canonical polar quadrupole span. -/
theorem focusingProjectedScalarCoordinate_degreeZero (i : Axis × Axis) (j : Fin 1) :
    focusingProjectedScalarCoordinate i ⟨0,j⟩ ∈ Submodule.span ℝ
      (range (fun k : Fin 5 => focusingTensorModeLp modes (polarQuadrupoleMode k))) := by
  let u := modes.Y 0 j 0 • EuclideanSpace.single i (1 : ℝ)
  have hConst (n : Space3) : modes.Y 0 j n = modes.Y 0 j 0 := by
    simpa only [zero_smul,pow_zero,one_mul] using (modes.homogeneous 0 j 0 n).symm
  have he : focusingProjectedScalarCoordinate i ⟨0,j⟩ =
      focusingSmoothProjectedTensor (fun _ => u) contDiff_const := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [focusingProjectedScalarCoordinate_ae i ⟨0,j⟩,projectedConstant_ae u] with n hn hC
    rw [hn,hC,hConst]
  obtain ⟨q,hq⟩ := focusingSmoothProjectedTensor_const_polarQuadrupole u
  rw [he,hq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

end QG.Scalar.Laboratory
