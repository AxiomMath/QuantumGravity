import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceGaussian
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWick
import QG.Scalar.Geometry.CalibrationNative.NativeHeatCorrection

/-! The quadratic expectation of the actual Gaussian equals the real
Hessian contraction used in the compact fitted symbol. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.NativeAntiWickCoherent QG.Scalar.Geometry.NativeGaussianMoments
open QG.Scalar.Geometry.NativeHeatCorrection
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments
open private regularTraceGaussian_coordinate_second from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceGaussian

set_option maxHeartbeats 600000

private theorem regularTraceGaussian_bilinear (P : DS.Modes) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (MeshSpace P)) (Q : MeshSpace P →L[ℝ] MeshSpace P →L[ℝ] ℝ) :
    (∫ ξ, Q ξ ξ ∂gaussian P) = (1 / 2 : ℝ) * ∑ i, Q (b i) (b i) := by
  classical
  let innerTerm (i k : ι) (ξ : MeshSpace P) := ⟪b i, ξ⟫_ℝ * ⟪b k, ξ⟫_ℝ
  have hInner (i k : ι) : Integrable (innerTerm i k) (gaussian P) := by
    refine (gaussian_integrable_sq P).mono' (by unfold innerTerm; fun_prop) ?_
    exact ae_of_all _ fun ξ => by
      have h (j : ι) : ‖⟪b j, ξ⟫_ℝ‖ ≤ ‖ξ‖ := by
        simpa only [b.orthonormal.norm_eq_one j, one_mul] using norm_inner_le_norm (b j) ξ
      change ‖⟪b i, ξ⟫_ℝ * ⟪b k, ξ⟫_ℝ‖ ≤ _
      rw [norm_mul, pow_two]
      exact mul_le_mul (h i) (h k) (norm_nonneg _) (norm_nonneg _)
  have hExpand (ξ : MeshSpace P) :
      Q ξ ξ = ∑ i, ∑ k, innerTerm i k ξ * Q (b i) (b k) := by
    have hv := b.sum_repr' ξ
    calc
      _ = Q (∑ i, ⟪b i, ξ⟫_ℝ • b i) ξ := congrArg (fun x => Q x ξ) hv.symm
      _ = ∑ i, ⟪b i, ξ⟫_ℝ * Q (b i) ξ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [congrArg (Q (b i)) hv.symm, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [innerTerm, mul_assoc]
  have hInt (i k : ι) : Integrable (fun ξ => innerTerm i k ξ * Q (b i) (b k)) (gaussian P) :=
    (hInner i k).mul_const _
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hInt i k)]
  simp_rw [integral_finsetSum _ (fun k _ => hInt _ k), integral_mul_const, innerTerm,
    regularTraceGaussian_coordinate_second P, b.inner_eq_ite]
  simp [mul_ite, ite_mul, Finset.mul_sum]

theorem regularModeLaplacian_eq_delta (P : DS.Modes) {B : MeshSpace P → ℝ}
    (hB : ContDiff ℝ 2 B) : regularModeLaplacian P B = delta P B := by
  ext z
  have hdiff : Differentiable ℝ (fderiv ℝ B) :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hDir (v : MeshSpace P) :
      fderiv ℝ (fun q => fderiv ℝ B q v) z v = fderiv ℝ (fderiv ℝ B) z v v := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp z (hdiff z).hasFDerivAt
    rw [show (fun q => fderiv ℝ B q v) = ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ B) from rfl,
      h.fderiv]
    rfl
  simp only [regularModeLaplacian, delta, hDir, smul_eq_mul]
  rfl

private theorem regularTraceGaussian_hessian (P : DS.Modes) (B : MeshSpace P → ℝ)
    (z : MeshSpace P) :
    (∫ ξ, (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 B z (fun _ => ξ) ∂gaussian P) = delta P B z := by
  let b := Pi.orthonormalBasis (fun _ : Fin P.d => Complex.orthonormalBasisOneI)
  let Q := fderiv ℝ (fderiv ℝ B) z
  have hQ (u : MeshSpace P) :
      iteratedFDeriv ℝ 2 B z (fun _ => u) = Q u u := by
    exact iteratedFDeriv_two_apply B z (fun _ => u)
  simp_rw [hQ]
  rw [integral_const_mul, regularTraceGaussian_bilinear P b Q]
  unfold delta
  rw [show (∑ i, Q (b i) (b i)) = (∑ i : Fin P.d,
      (Q (PiLp.single 2 i 1) (PiLp.single 2 i 1) +
        Q (PiLp.single 2 i Complex.I) (PiLp.single 2 i Complex.I))) by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp [b, Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI]]
  rw [smul_eq_mul, ← mul_assoc]
  norm_num
  rfl

end QG.Scalar.Fields
