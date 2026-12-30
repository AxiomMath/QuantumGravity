import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngular
import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAngular
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
import QG.ScalarModel.NullFace

/-! Canonical degree-two harmonic entries in the angular contraction. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null Matrix
open scoped Matrix
namespace QG.Scalar.Laboratory

/-- The actual first allowed odd tensor row. -/
def oddQuadrupoleMode (j : Fin 5) : ModeIndex := ⟨.odd, 2, j, fun _ => le_rfl⟩

private def quadrupoleMatrix (H : Harmonics) (j : Fin 5) : Mat3 :=
  Matrix.of fun a b => scalarQuadrupoleForm H j (axis a) (axis b)

private theorem oddQuadHessian_eq (H : Harmonics) (j : Fin 5) (n : Space3) :
    QG.Scalar.Barriers.cartesianHessian (H.atMode (oddQuadrupoleMode j)) n =
      (2 : ℝ) • quadrupoleMatrix H j := by
  let Y := H.atMode (oddQuadrupoleMode j)
  have hs : ContDiff ℝ 2 Y := H.smooth 2 j 2
  have hhom (a : ℝ) (x : Space3) : Y (a • x) = a^(1+1) * Y x :=
    H.homogeneous 2 j a x
  have hD : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) 0) 0 :=
    ((hs.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0).hasFDerivAt
  ext a b
  change partialD (partialD Y a) b n = 2 * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ Y) 0 (axis a) (axis b))
  have hfirst : ContDiff ℝ 1 (partialD Y a) := QG.Geometry.partialD_smooth (m := 1) hs a
  have h0 := QG.Scalar.Barriers.partialD_homogeneous (l := 0) hfirst
    (QG.Scalar.Barriers.partialD_homogeneous (l := 1) (hs.of_le (by decide)) hhom a) b 0 n
  simp only [zero_smul, pow_zero, one_mul] at h0
  rw [← h0]
  have hAt := (ContinuousLinearMap.apply ℝ ℝ (axis a)).hasFDerivAt.comp 0 hD
  unfold partialD
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (axis a)) ∘ fderiv ℝ Y) 0 (axis b) = _
  rw [hAt.fderiv]
  change fderiv ℝ (fderiv ℝ Y) 0 (axis b) (axis a) =
    2 * (2⁻¹ * fderiv ℝ (fderiv ℝ Y) 0 (axis a) (axis b))
  rw [(hs.contDiffAt (x := (0 : Space3))).isSymmSndFDerivAt (by simp) (axis b) (axis a)]
  ring

private theorem quadrupoleMatrix_symm (H : Harmonics) (j : Fin 5) :
    (quadrupoleMatrix H j).IsSymm := by
  ext a b
  have h := QG.Scalar.Barriers.cartesianHessian_symm (f := H.atMode (oddQuadrupoleMode j))
    (H.smooth 2 j 2) 0
  rw [oddQuadHessian_eq] at h
  have hh := congrFun (congrFun h a) b
  change 2 * quadrupoleMatrix H j b a = 2 * quadrupoleMatrix H j a b at hh
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hh

private def oddQuadraticScreen (Q : Mat3) (n : Space3) : Mat3 :=
  let E := crossMatrix n * TTproject n ((2 : ℝ) • Q)
  (2 : ℝ)⁻¹ • (E + Eᵀ)

/-- The frozen unit tensor harmonic is the normalized rotated trace-free
tangential Hessian of the actual scalar quadrupole. -/
theorem oddQuadrupole_tensorHarmonic_eq (H : Harmonics) (j : Fin 5) (n : Space3) :
    tensorHarmonic H (oddQuadrupoleMode j) n =
      Real.sqrt (1 / 12) • oddQuadraticScreen (quadrupoleMatrix H j) n := by
  have hh : sphereHess (H.atMode (oddQuadrupoleMode j)) n =
      TTproject n ((2 : ℝ) • quadrupoleMatrix H j) := by
    change TTproject n (QG.Scalar.Barriers.cartesianHessian _ n) = _
    rw [oddQuadHessian_eq]
  have hn : (2 : ℝ) / (angular (oddQuadrupoleMode j) * (angular (oddQuadrupoleMode j) - 2)) =
      1 / 12 := by norm_num [angular, oddQuadrupoleMode]
  unfold tensorHarmonic oddQuadraticScreen
  rw [hh]
  dsimp only
  rw [hn]
  rfl

private theorem crossMatrix_normal (n : Space3) :
    crossMatrix n *ᵥ (fun i => n i) = 0 := by
  funext i
  fin_cases i <;> simp [crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem crossMatrix_mul_Project (n : Space3) : crossMatrix n * Project n = crossMatrix n := by
  let v : Axis → ℝ := fun i => n i
  have hp : Project n = 1 - (‖n‖^2)⁻¹ • vecMulVec v v := by
    ext a b
    simp only [Project, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Matrix.one_apply, kr, v]
    ring
  rw [hp, mul_sub, mul_one, Matrix.mul_smul, mul_vecMulVec, crossMatrix_normal]
  simp

/-- The physical angular one-form of the frozen odd row. The projection
along the normal drops out under the cross product. -/
theorem oddQuadrupole_oddCurl_eq (H : Harmonics) (j : Fin 5) (n : Space3) :
    (oddCurl (H.atMode (oddQuadrupoleMode j)) n).ofLp =
      (-crossMatrix n) *ᵥ ((2 : ℝ) • (quadrupoleMatrix H j *ᵥ fun a => n a)) := by
  let Y := H.atMode (oddQuadrupoleMode j)
  have hH := oddQuadHessian_eq H j n
  have hgrad (a : Axis) : partialD Y a n =
      ((2 : ℝ) • (quadrupoleMatrix H j *ᵥ fun b => n b)) a := by
    have hh := QG.Scalar.Barriers.cartesianHessian_radial (l := 1)
      (f := Y) (H.smooth 2 j 2) (fun s x => H.homogeneous 2 j s x) n a
    dsimp only [Y] at hh
    rw [hH, smul_mulVec, Nat.cast_one, one_mul] at hh
    exact hh.symm
  have hg : (sphereGradient Y n).ofLp =
      Project n *ᵥ ((2 : ℝ) • (quadrupoleMatrix H j *ᵥ fun b => n b)) := by
    change Project n *ᵥ (fun a => partialD Y a n) = _
    simp_rw [hgrad]
  change (-crossMatrix n) *ᵥ (sphereGradient Y n).ofLp = _
  rw [hg, mulVec_mulVec, neg_mul, crossMatrix_mul_Project]

end QG.Scalar.Laboratory
