import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPullOrientation
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciAngularChart
import QG.Scalar.Measurements.NullFaces.Flux.FaceCurrentAbsolute

/-! Normal density at the pole of the rotated stereographic chart. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.Gauge (jacobian matrixOf matrixOf_apply matrixOf_comp)
open scoped ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Laboratory

open private base pole_coords stereo stereoChart stereoChart_smooth stereoTangent
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_rotation flatRicci_directions flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedBondi_quotientFrame from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
open private radialSliceDeriv radialSliceDeriv_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1900000

private theorem seedFluxPull_rotation_orthogonal (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let R := matrixOf (flatRicci_rotation O)
    Rᵀ * R = 1 := by
  intro R
  have hCol (i : Index) : R i 0 = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [R,matrixOf_apply,flatRicci_rotation,unit4,at4]
  have hRow (i : Index) : R 0 i = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [R,matrixOf_apply,flatRicci_rotation,unit4,at4]
  have hSp (i j : Axis) : R i.succ j.succ = (O (axis j)) i := rfl
  have hInner (i j : Axis) :
      (∑ k : Axis, (O (axis i)) k * (O (axis j)) k) = if i = j then 1 else 0 := by
    rw [← NativePilotAdmission.grazingInner_coords, O.inner_map_map]
    simp [axis,EuclideanSpace.inner_single_left,PiLp.single_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [Fin.sum_univ_succ]
    simp [hCol]
  · rw [Fin.sum_univ_succ]
    simp [hCol,hRow, Ne.symm (Fin.succ_ne_zero j)]
  · rw [Fin.sum_univ_succ]
    simp [hCol,hRow]
  · rw [Fin.sum_univ_succ]
    simpa only [hRow, Fin.succ_ne_zero, ite_false, zero_mul, zero_add, hSp, Fin.succ_inj] using hInner i j

private theorem seedFluxPull_stereo_jacobian {q : QuotientPoint → QuotientPoint} {u r : ℝ}
    (hq : ContDiffAt ℝ 3 q (u,r)) :
    let U := fderiv ℝ q (u,r) (1,0)
    let A := fderiv ℝ q (u,r) (0,1)
    let ρ := (q (u,r)).2
    jacobian (stereoChart q) (facePastArealPole u r) =
      !![U.1,A.1,0,0; U.2,A.2,0,0; 0,0,2*ρ,0; 0,0,0,2*ρ] := by
  intro U A ρ
  let p := facePastArealPole u r
  let I := LinearIsometryEquiv.refl ℝ Space3
  have hp : base p = (u,r) := (pole_coords u r).1
  have hEq : flatRicci_chart q I = stereoChart q := by
    funext w
    change ((stereoChart q w).1,(stereoChart q w).2) = stereoChart q w
    rfl
  have hCols (i : Index) : fderiv ℝ (stereoChart q) p (unit4 i) =
      ![((U.1,U.2 • axis 0) : Four),(A.1,A.2 • axis 0),
        (0,(2*ρ) • axis 1),(0,(2*ρ) • axis 2)] i := by
    rw [← hEq, seedRicci_chart_derivative I (hp.symm ▸ hq), hp,
      show stereo p = axis 0 from flatRicci_stereo_pole _ _]
    change polarFrame q (u,r) (axis 0) (flatRicci_directions i) (stereoTangent i p) = _
    have hTan : stereoTangent i p = _ := flatRicci_stereoTangent_atPole u r i
    rw [hTan]
    have hDiff := hq.differentiableAt (by norm_num)
    fin_cases i
    · simpa [flatRicci_directions] using seedBondi_quotientFrame hDiff (axis 0) (1,0)
    · simpa [flatRicci_directions] using seedBondi_quotientFrame hDiff (axis 0) (0,1)
    · simp [flatRicci_directions, polarFrame, axis, EuclideanSpace.inner_single_left,
        ρ, smul_smul, mul_comm]
    · simp [flatRicci_directions, polarFrame, axis, EuclideanSpace.inner_single_left,
        ρ, smul_smul, mul_comm, Matrix.cons_val_three]
  ext i j
  change at4 (fderiv ℝ (stereoChart q) p (unit4 j)) i = _
  rw [hCols]
  refine Fin.cases ?_ (fun a => ?_) i
  · fin_cases j <;> rfl
  · simp only [at4, Fin.cases_succ]
    fin_cases j <;> fin_cases a <;>
      norm_num [axis, EuclideanSpace.single, PiLp.single_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The original radial graph conormal becomes the chart's clock component
with a factor of minus four, from the incoming orientation and the pole's
stereographic area factor. Arbitrary orthogonal rotations give the same result. -/
theorem seedFluxPull_pole_normal {q : QuotientPoint → QuotientPoint} {u r : ℝ}
    (hq : ContDiffAt ℝ 3 q (u,r)) (hρ : 0 < (q (u,r)).2)
    (hΔ : seedFluxQuotientDet q (u,r) < 0) (O : Space3 ≃ₗᵢ[ℝ] Space3) (j : Index → ℝ) :
    let p := facePastArealPole u r
    let Y := flatRicci_chart q O
    let t' := deriv (fun s => (q (u,s)).1) r
    let ρ' := deriv (fun s => (q (u,s)).2) r
    let ρ := (q (u,r)).2
    (jacobian Y p).det ≠ 0 ∧
    (|(jacobian Y p).det| • ((jacobian Y p)⁻¹ *ᵥ j)) 0 =
      -4 * (ρ ^ 2 * (ρ' * j 0 - t' * ∑ i : Axis, (O (axis 0)) i * j i.succ)) := by
  intro p Y t' ρ' ρ
  let U := fderiv ℝ q (u,r) (1,0)
  let A := fderiv ℝ q (u,r) (0,1)
  let Δ := U.1 * A.2 - U.2 * A.1
  let B : Tensor := !![U.1,A.1,0,0; U.2,A.2,0,0; 0,0,2*ρ,0; 0,0,0,2*ρ]
  let R := matrixOf (flatRicci_rotation O)
  have hJ : jacobian Y p = R * B := by
    have hp : base p = (u,r) := (pole_coords u r).1
    have hC := (flatRicci_rotation O).hasFDerivAt.comp p
      ((stereoChart_smooth (hp.symm ▸ hq)).differentiableAt (by norm_num)).hasFDerivAt
    change matrixOf (fderiv ℝ ((flatRicci_rotation O) ∘ stereoChart q) p) = _
    rw [hC.fderiv,matrixOf_comp]
    exact congrArg (R * ·) (seedFluxPull_stereo_jacobian hq)
  have hBdet : B.det = Δ * (2*ρ)^2 := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    norm_num [B,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_three]
    dsimp only [Δ]
    ring
  have hOrth : Rᵀ * R = 1 := seedFluxPull_rotation_orthogonal O
  have hRdet : |R.det| = 1 := by
    have h := congrArg Matrix.det hOrth
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,← pow_two] at h
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,h,one_pow])
  have hJdet : (jacobian Y p).det ≠ 0 := by
    have hRdet' : R.det ≠ 0 := by intro h; simp [h] at hRdet
    rw [hJ,Matrix.det_mul,hBdet]
    exact mul_ne_zero hRdet' (mul_ne_zero hΔ.ne (pow_ne_zero _ (mul_ne_zero (by norm_num) hρ.ne')))
  refine ⟨hJdet, ?_⟩
  have hAbs : |(jacobian Y p).det| = |B.det| := by rw [hJ,Matrix.det_mul,abs_mul,hRdet,one_mul]
  have hInv : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hOrth
  let k := Rᵀ *ᵥ j
  have hRead := faceWard_transverse_normalComponent B
    (by rw [hBdet]; exact mul_ne_zero hΔ.ne (pow_ne_zero _ (mul_ne_zero (by norm_num) hρ.ne')))
    k (show Δ ≠ 0 from hΔ.ne) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl)
  have hk₀ : k 0 = j 0 := by
    have hCol (i : Index) : R i 0 = if i = 0 then 1 else 0 := by
      refine Fin.cases ?_ (fun a => ?_) i
      · rfl
      · simp [R,matrixOf_apply,flatRicci_rotation,unit4,at4]
    simp [k,Matrix.mulVec,dotProduct,hCol]
  have hk₁ : k 1 = ∑ i : Axis, (O (axis 0)) i * j i.succ := by
    rw [show k 1 = ∑ i, R i 1 * j i from rfl,Fin.sum_univ_succ]
    simp only [show R 0 1 = 0 from rfl, zero_mul, zero_add,
      show ∀ i : Axis, R i.succ 1 = (O (axis 0)) i from fun _ => rfl]
  have hRatio : |B.det| / Δ = -4 * ρ^2 := by
    rw [hBdet,abs_mul,abs_of_neg (show Δ < 0 from hΔ),abs_of_nonneg (sq_nonneg _)]
    field_simp [show Δ ≠ 0 from hΔ.ne]
    ring
  have hqa := hq.differentiableAt (by norm_num)
  have ht : t' = A.1 := by
    rw [show t' = radialSliceDeriv (fun w => (q w).1) (u,r) from rfl,
      radialSliceDeriv_eq hqa.fst, hqa.hasFDerivAt.fst.fderiv]
    rfl
  have hrad : ρ' = A.2 := by
    rw [show ρ' = radialSliceDeriv (fun w => (q w).2) (u,r) from rfl,
      radialSliceDeriv_eq hqa.snd, hqa.hasFDerivAt.snd.fderiv]
    rfl
  rw [hAbs,hJ,Matrix.mul_inv_rev,hInv,← Matrix.mulVec_mulVec,hRead,hk₀,hk₁,hRatio,ht,hrad]
  ring

end QG.Scalar.Laboratory
