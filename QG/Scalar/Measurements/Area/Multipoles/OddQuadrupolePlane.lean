import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphere
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance

/-! Fourier contraction of the actual odd quadrupole on the whole sphere,
including its phase and the master normalization. -/

noncomputable section
open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Laboratory

open private axialUnit axialOddProjection oddZonalPlane from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphere
open private screenMatrix angularPoint axialOddHessian from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngular
open private oddQuadraticScreen quadrupoleMatrix quadrupoleMatrix_symm from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private frameMatrix frameMatrix_mulVec frameMatrix_det_ne_zero pullScreen pullScreen_trace
  frameMatrix_mul_transpose pullScreen_transpose dot3_scale_right mixedQuadraticEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
open private skyMap skyEquiv skyEquiv_preserving basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private plane from QG.Scalar.Measurements.Area.Modular.AreaFlux

private def axisCycleCoord (x : Space3) : Space3 := angularPoint (x 2) (x 0) (x 1)

private def axisCycle : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := axisCycleCoord
  invFun x := angularPoint (x 1) (x 2) (x 0)
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl
  norm_map' x := by
    change ‖axisCycleCoord x‖ = ‖x‖
    have h : ‖axisCycleCoord x‖^2 = ‖x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [axisCycleCoord, angularPoint]
      ring
    nlinarith [norm_nonneg x, norm_nonneg (axisCycleCoord x)]

private theorem axialFrame (e : Space3) (he : ‖e‖ = 1) :
    ∃ S : Space3 ≃ₗᵢ[ℝ] Space3, S axialUnit = e := by
  obtain ⟨b, hb⟩ := basis_at_direction e he
  refine ⟨axisCycle.trans b.repr.symm, ?_⟩
  have h : axisCycle axialUnit = EuclideanSpace.single 0 1 := by
    ext a
    fin_cases a <;> simp [axisCycle, axisCycleCoord, axialUnit, angularPoint, EuclideanSpace.single]
  rw [LinearIsometryEquiv.trans_apply, h, b.repr_symm_single, hb]

private theorem axialScreen_eq (Z : Mat3) (hS : Z.IsSymm) (htr : Z.trace = 0)
    (hn : Z *ᵥ axialUnit.ofLp = 0) :
    Z = screenMatrix (Z 0 0) (Z 0 1) := by
  have hcol (a : Axis) : Z a 2 = 0 := by
    have h := congrFun hn a
    simpa [axialUnit, angularPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hsym (a b : Axis) : Z a b = Z b a := congrFun (congrFun hS b) a
  have hrow (a : Axis) : Z 2 a = 0 := (hsym _ _).trans (hcol a)
  have hdiag : Z 1 1 = -(Z 0 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hcol, add_zero] at htr
    linarith
  ext a b
  fin_cases a <;> fin_cases b <;> simp [screenMatrix, hcol, hrow, hdiag, hsym 1 0]

private def oddQuadraticPlane (Q Z : Mat3) (k : Space3) (r : ℝ) : ℂ :=
  ∫ n : Angle, (mixedQuadraticEntry Q Z n.val : ℂ) * plane k (r • n.val) ∂solid

/-- Rotation to the momentum axis retains both the tensor and mixed signs.
No axis or choice of orientation occurs in the resulting contraction. -/
theorem oddQuadraticPlane_zonal (Q Z : Mat3) (hQ : Q.IsSymm) (hZ : Z.IsSymm)
    (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0) (r : ℝ) :
    oddQuadraticPlane Q Z k r =
      -(dot3 Z (oddQuadraticScreen Q (‖k‖⁻¹ • k)) : ℂ) / 2 * oddZonalPlane k r := by
  let ρ := ‖k‖
  let e := ρ⁻¹ • k
  have hρ : 0 < ρ := norm_pos_iff.mpr hk
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne']
  obtain ⟨S, hS⟩ := axialFrame e he
  let R := frameMatrix S
  let Q' := pullScreen R Q
  let Z' := pullScreen R Z
  have hQ' : Q'.IsSymm := by
    change (pullScreen R Q)ᵀ = pullScreen R Q
    rw [← pullScreen_transpose, hQ]
  have hZ' : Z'.IsSymm := by
    change (pullScreen R Z)ᵀ = pullScreen R Z
    rw [← pullScreen_transpose, hZ]
  have hn : Z' *ᵥ axialUnit.ofLp = 0 := by
    dsimp only [Z', pullScreen]
    rw [← mulVec_mulVec, frameMatrix_mulVec, hS, ← mulVec_mulVec]
    change Rᵀ *ᵥ (Z *ᵥ (ρ⁻¹ • k.ofLp)) = 0
    rw [mulVec_smul, hZk, smul_zero, mulVec_zero]
  have hZ'form : Z' = screenMatrix (Z' 0 0) (Z' 0 1) :=
    axialScreen_eq Z' hZ' ((pullScreen_trace (frameMatrix_mul_transpose S) Z).trans htr) hn
  have hK : S (ρ • axialUnit) = k := by
    rw [map_smul, hS]
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hphase (n : Space3) : plane k (r • S n) = plane (ρ • axialUnit) (r • n) := by
    unfold plane
    rw [← hK, ← map_smul, S.inner_map_map]
  have hsphere : oddZonalPlane k r = oddZonalPlane (ρ • axialUnit) r := by
    unfold oddZonalPlane
    let F (n : Angle) : ℂ :=
      ((⟪k,n.val⟫_ℝ / ‖k‖) * (1 - (⟪k,n.val⟫_ℝ / ‖k‖)^2) : ℝ) * plane k (r • n.val)
    change (∫ n, F n ∂solid) = _
    rw [← (skyEquiv_preserving S).integral_comp' F]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      change ((⟪k, S n.val⟫_ℝ / ‖k‖) * (1 - (⟪k, S n.val⟫_ℝ / ‖k‖)^2) : ℝ) *
        plane k (r • S n.val) = _
      rw [hphase, ← hK]
      simp only [S.inner_map_map, S.norm_map]
  have hm (n : Angle) : mixedQuadraticEntry Q' Z' n.val =
      oddQuadrupoleMixedEntry Q' (Z' 0 0) (Z' 0 1) (n.val 0) (n.val 1) (n.val 2) := by
    have h : angularPoint (n.val 0) (n.val 1) (n.val 2) = n.val := by
      ext a
      fin_cases a <;> rfl
    unfold mixedQuadraticEntry oddQuadrupoleMixedEntry
    rw [h, ← hZ'form]
  have hA : oddQuadraticPlane Q Z k r =
      (R.det : ℂ) * axialOddProjection Q' (Z' 0 0) (Z' 0 1) ρ r := by
    unfold oddQuadraticPlane axialOddProjection
    let F (n : Angle) : ℂ := (mixedQuadraticEntry Q Z n.val : ℂ) * plane k (r • n.val)
    change (∫ n, F n ∂solid) = _
    rw [← (skyEquiv_preserving S).integral_comp' F, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      change (mixedQuadraticEntry Q Z (S n.val) : ℂ) * plane k (r • S n.val) = _
      rw [hphase, mixedQuadraticEntry_frame, Complex.ofReal_mul, hm]
      ring
  have hD := oddQuadraticScreen_framePair S Q Z axialUnit
  rw [hS] at hD
  change dot3 Z (oddQuadraticScreen Q e) = R.det * dot3 Z' (axialOddHessian Q') at hD
  rw [hA, axialOddProjection_eq Q' hQ' _ _ _ _ hρ, hsphere, hD, Complex.ofReal_mul]
  rw [← hZ'form]
  ring

/-- The full angular Fourier projection with the canonical angular
one-form and normalized tensor harmonic. The derivative factor from the
master read is \(-i\lvert k\rvert\). -/
theorem oddQuadrupoleCanonicalPlane (H : Harmonics) (j : Fin 5) (Z : Mat3)
    (hZ : Z.IsSymm) (htr : Z.trace = 0) {k : Space3} (hk : k ≠ 0) (hZk : Z *ᵥ k.ofLp = 0)
    {r : ℝ} (hr : 0 < r) :
    ((-Complex.I * (‖k‖ : ℂ)) * (r : ℂ)^2 / Real.sqrt 12) *
      (∫ n : Angle,
        ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
          plane k (r • n.val) ∂solid) =
    (dot3 Z (tensorHarmonic H (oddQuadrupoleMode j) (‖k‖⁻¹ • k)) : ℂ) *
      ((r : ℂ) * scalarQuadrupoleZonalPlane k r) := by
  let Q := quadrupoleMatrix H j
  let D := dot3 Z (oddQuadraticScreen Q (‖k‖⁻¹ • k))
  have hC : (∫ n : Angle,
      ((Z *ᵥ n.val.ofLp) ⬝ᵥ (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp : ℝ) *
        plane k (r • n.val) ∂solid) = oddQuadraticPlane Q Z k r := by
    unfold oddQuadraticPlane
    simp_rw [oddQuadrupole_oddCurl_eq, mixedQuadraticEntry, Q]
  have hnorm : Real.sqrt (1 / 12) = (Real.sqrt 12)⁻¹ := by rw [one_div, Real.sqrt_inv]
  rw [hC, oddQuadraticPlane_zonal Q Z (quadrupoleMatrix_symm H j) hZ htr hk hZk,
    oddQuadrupole_tensorHarmonic_eq, dot3_scale_right, hnorm]
  push_cast
  have h := oddZonalPlane_eq k hk hr
  change ((-Complex.I * (‖k‖ : ℂ)) * (r : ℂ)^2 / Real.sqrt 12) *
      (-(D : ℂ) / 2 * oddZonalPlane k r) =
    ((Real.sqrt 12 : ℂ)⁻¹ * (D : ℂ)) * ((r : ℂ) * scalarQuadrupoleZonalPlane k r)
  linear_combination ((Real.sqrt 12 : ℂ)⁻¹ * (D : ℂ) * (r : ℂ) / 2) * h

end QG.Scalar.Laboratory
