import QG.Scalar.Measurements.Stations.AngularModes.StationAngularChart
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant

/-! The derivative determinant of the height–azimuth ray chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

/-- The coordinate order radius, height, azimuth gives the signed determinant
`-r²` on either horizontal half-space. -/
theorem stationAngularJacobian_signed {d : ℝ} (hd : d^2 = 1) {p : Space3}
    (hp : p ∈ stationAngularDomain) :
    DifferentiableAt ℝ (stationAngularRay d) p ∧
      (fderiv ℝ (stationAngularRay d) p).det = -((p 0)^2) := by
  obtain ⟨_, hz, _⟩ := hp
  have hArg : 0 < 1-(p 1)^2 := by
    have h₁ : 0 < 1-p 1 := sub_pos.mpr hz.2
    have h₂ : 0 < 1+p 1 := by linarith only [hz.1]
    nlinarith only [mul_pos h₁ h₂]
  let P (i : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let ρ (x : Space3) := Real.sqrt (1-(x 1)^2)
  let a := ρ p
  let c := Real.cos (p 2)
  let s := Real.sin (p 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hArg
  have hRad : HasFDerivAt (fun x : Space3 => x 0) (P 0) p := (P 0).hasFDerivAt
  have hHeight : HasFDerivAt (fun x : Space3 => x 1) (P 1) p := (P 1).hasFDerivAt
  have hAz : HasFDerivAt (fun x : Space3 => x 2) (P 2) p := (P 2).hasFDerivAt
  have hRho : HasFDerivAt ρ ((-p 1/a) • P 1) p := by
    have h := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub (hHeight.pow 2)).sqrt hArg.ne'
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply, zero_apply, Nat.reduceSub, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    change (1/(2*a)) * (0 - (2*p 1) * P 1 v) = (-p 1/a) * P 1 v
    field_simp [ha.ne']
    ring
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![d*a*c, -(p 0*d*(p 1)*c/a), -(p 0*d*a*s);
       d*a*s, -(p 0*d*(p 1)*s/a), p 0*d*a*c;
       p 1, p 0, 0]
  let J (i : Fin 3) : Space3 →L[ℝ] ℝ :=
    M i 0 • P 0 + M i 1 • P 1 + M i 2 • P 2
  have hRow (i : Fin 3) : HasFDerivAt (fun x => stationAngularRay d x i) (J i) p := by
    fin_cases i
    · change HasFDerivAt (fun x : Space3 => x 0 * (d * ρ x * Real.cos (x 2))) (J 0) p
      refine (hRad.mul ((hRho.const_mul d).mul hAz.cos)).congr_fderiv ?_
      ext v
      simp [J, M, a, c, s]
      ring
    · change HasFDerivAt (fun x : Space3 => x 0 * (d * ρ x * Real.sin (x 2))) (J 1) p
      refine (hRad.mul ((hRho.const_mul d).mul hAz.sin)).congr_fderiv ?_
      ext v
      simp [J, M, a, c, s]
      ring
    · change HasFDerivAt (fun x : Space3 => x 0 * x 1) (J 2) p
      refine (hRad.mul hHeight).congr_fderiv ?_
      ext v
      simp [J, M]
      ring
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  let F := L.comp (ContinuousLinearMap.pi J)
  have hDeriv : HasFDerivAt (stationAngularRay d) F p :=
    L.hasFDerivAt.comp p (hasFDerivAt_pi.mpr hRow)
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hBasis (i j : Fin 3) : P i (b j) = if i = j then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin 3) ℝ j) i = _
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hMatrix : LinearMap.toMatrix b b F.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change J i (b j) = M i j
    simp only [J, add_apply, smul_apply, smul_eq_mul, hBasis]
    fin_cases j <;> norm_num
  have hDet : M.det = -((p 0)^2) := calc
    _ = -((p 0)^2) * d^2 * (a^2+(p 1)^2) * (s^2+c^2) := by
      rw [Matrix.det_fin_three]
      simp [M]
      field_simp [ha.ne']
      ring
    _ = _ := by
      dsimp only [a, ρ, s, c]
      rw [hd, Real.sq_sqrt hArg.le, Real.sin_sq_add_cos_sq]
      ring
  refine ⟨hDeriv.differentiableAt, ?_⟩
  rw [hDeriv.fderiv]
  change F.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b, hMatrix]
  exact hDet

/-- The Jacobian density in the height–azimuth chart is the squared radius. -/
theorem stationAngularJacobian {d : ℝ} (hd : d^2 = 1) {p : Space3} (hp : p ∈ stationAngularDomain) :
    DifferentiableAt ℝ (stationAngularRay d) p ∧
      |(fderiv ℝ (stationAngularRay d) p).det| = (p 0)^2 := by
  obtain ⟨hDiff, hDet⟩ := stationAngularJacobian_signed hd hp
  exact ⟨hDiff, by rw [hDet, abs_neg, abs_of_nonneg (sq_nonneg _)]⟩


end QG.Scalar.Measurements.Stations
