import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceHessian
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceTaylor

/-! Fourth-order diagonal bias after subtracting the actual Gaussian trace. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Geometry.NativeAntiWickCoherent QG.Scalar.Geometry.NativeAntiWickBias
open QG.Scalar.Geometry.NativeGaussianMoments
open QG.Scalar.Geometry.NativeGaussianComparison
open QG.Scalar.Geometry.NativeHeatCorrection
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments
open private regularTraceGaussian_even from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceGaussian
open private regularTraceGaussian_hessian from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceHessian
open private regularTraceTaylor_even from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceTaylor

set_option maxHeartbeats 3600000

private theorem regularTraceGaussian_taylor (P : DS.Modes) {B : MeshSpace P → ℝ}
    (hB : ContDiff ℝ 4 B) (hcomp : HasCompactSupport B) {M : ℝ≥0}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 4 B z‖ ≤ M) (ε : ℝ) (z : MeshSpace P) :
    ‖QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε B z - B z - ε ^ 2 * delta P B z‖ ≤
      ε ^ 4 * ((M : ℝ) * (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2) / 6) := by
  let G (ξ : MeshSpace P) := B (z + ε • ξ)
  let Q (ξ : MeshSpace P) := (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 B z (fun _ => ξ)
  have hQ (ξ : MeshSpace P) : ‖Q ξ‖ ≤ (‖iteratedFDeriv ℝ 2 B z‖ / 2) * ‖ξ‖ ^ 2 := by
    simp only [Q, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have hOp := (iteratedFDeriv ℝ 2 B z).le_opNorm (fun _ => ξ)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hOp
    linarith
  have hQc : Continuous Q := by
    unfold Q
    exact continuous_const.mul ((iteratedFDeriv ℝ 2 B z).cont.comp (continuous_pi fun _ => continuous_id))
  have hQi := ((gaussian_integrable_sq P).const_mul (‖iteratedFDeriv ℝ 2 B z‖ / 2)).mono'
    hQc.aestronglyMeasurable (ae_of_all _ hQ)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuous hB.continuous
  have hG (g : MeshSpace P → MeshSpace P) (hg : Continuous g) :
      Integrable (fun ξ => B (g ξ)) (gaussian P) :=
    (integrable_const C).mono' (hB.continuous.comp hg).aestronglyMeasurable (ae_of_all _ fun ξ => hC (g ξ))
  have hGpos : Integrable G (gaussian P) := hG _ (by fun_prop)
  have hGneg : Integrable (fun ξ => G (-ξ)) (gaussian P) := hG _ (by fun_prop)
  let R (ξ : MeshSpace P) := (G ξ + G (-ξ)) / 2 - B z - ε ^ 2 * Q ξ
  have hRi : Integrable R (gaussian P) :=
    (((hGpos.add hGneg).div_const _).sub (integrable_const _)).sub (hQi.const_mul _)
  have hRewrite (ξ : MeshSpace P) : ε ^ 2 * Q ξ =
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 B z (fun _ => ε • ξ) := by
    simp only [Q, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_left_comm]
  have hR (ξ : MeshSpace P) : ‖R ξ‖ ≤ ((M : ℝ) * ε ^ 4 / 6) * ‖ξ‖ ^ 4 := by
    dsimp only [R, G]
    rw [hRewrite, smul_neg, ← sub_eq_add_neg]
    have h := regularTraceTaylor_even hB hM z (ε • ξ)
    rw [norm_smul, mul_pow, show ‖ε‖ ^ 4 = ε ^ 4 from (show Even 4 by decide).pow_abs ε] at h
    convert h using 1; ring
  have hRint : (∫ ξ, R ξ ∂gaussian P) =
      QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε B z - B z - ε ^ 2 * delta P B z := by
    have hPair : Integrable (fun ξ => (G ξ + G (-ξ)) / 2) (gaussian P) :=
      (hGpos.add hGneg).div_const _
    have hPairSub : Integrable (fun ξ => (G ξ + G (-ξ)) / 2 - B z) (gaussian P) :=
      hPair.sub (integrable_const _)
    have hSub := integral_sub hPairSub (hQi.const_mul (ε ^ 2))
    change (∫ ξ, R ξ ∂gaussian P) =
      _ at hSub
    rw [hSub]
    have hConst := integral_sub hPair (integrable_const (μ := gaussian P) (B z))
    rw [show (∫ ξ, (G ξ + G (-ξ)) / 2 - B z ∂gaussian P) =
      (∫ ξ, (G ξ + G (-ξ)) / 2 ∂gaussian P) -
        (∫ ξ : MeshSpace P, B z ∂gaussian P) from hConst]
    rw [integral_div, integral_add hGpos hGneg, regularTraceGaussian_even P G,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show (∫ ξ, Q ξ ∂gaussian P) = delta P B z from regularTraceGaussian_hessian P B z]
    unfold QG.Scalar.Geometry.NativeGaussianComparison.average G
    ring
  rw [← hRint]
  obtain ⟨h₄, hPrice⟩ := regularTraceGaussian_fourth P
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hRi.norm (h₄.const_mul ((M : ℝ) * ε ^ 4 / 6)) hR).trans ?_
  rw [integral_const_mul]
  calc
    _ ≤ ((M : ℝ) * ε ^ 4 / 6) * (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hPrice (by positivity)
    _ = _ := by ring

theorem regularTraceGaussian_corrected_bias (P : DS.Modes) (B : MeshSpace P → ℝ)
    (hB : ContDiff ℝ 4 B) (hcomp : HasCompactSupport B) {M : ℝ≥0}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 4 B z‖ ≤ M) (ε : ℝ) (z : MeshSpace P) :
    ‖QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε (corrected P B ε) z - B z‖ ≤
      ε ^ 4 * (M : ℝ) * (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2) := by
  let C := delta P B
  have hC : ContDiff ℝ 2 C := delta_contDiff P (k := 2) hB
  let L : ℝ≥0 := (P.d : ℝ≥0) / 2 * M
  have hLip : LipschitzWith L (fderiv ℝ C) := by
    apply lipschitzWith_of_nnnorm_fderiv_le
      ((hC.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    intro w
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ C)),
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    have hC' := (norm_iteratedFDeriv_delta_le P (k := 2) hB w).trans
      (mul_le_mul_of_nonneg_left (hM w) (by positivity))
    simpa only [L,
      NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat] using hC'
  have hAvgC : ‖QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε C z - C z‖ ≤ ε ^ 2 * ((L : ℝ) * P.d) := by
    simpa only [Pi.zero_apply, smul_zero, sub_zero, norm_zero, add_zero, gaussian_secondMoment] using
      heatCorrected_average_le (μ := gaussian P) C (0 : MeshSpace P → ℝ)
        (hC.differentiable (by norm_num)) hLip continuous_const
        (fun _ => norm_zero.le) (gaussian_integrable_norm P) (gaussian_integrable_sq P)
        (gaussian_mean P) ε z
  have hBavg := regularTraceGaussian_taylor P hB hcomp hM ε z
  have hBi : Integrable (fun ξ => B (z + ε • ξ)) (gaussian P) := by
    obtain ⟨D, hD⟩ := hcomp.exists_bound_of_continuous hB.continuous
    exact (integrable_const D).mono' (by fun_prop) (ae_of_all _ fun ξ => hD (z + ε • ξ))
  have hCi : Integrable (fun ξ => C (z + ε • ξ)) (gaussian P) := by
    obtain ⟨D, hD⟩ := (delta_compactSupport P hcomp).exists_bound_of_continuous hC.continuous
    exact (integrable_const D).mono' (hC.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ξ => hD (z + ε • ξ))
  have hSplit : QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε (corrected P B ε) z - B z =
      (QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε B z - B z - ε ^ 2 * C z) -
        ε ^ 2 * (QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε C z - C z) := by
    unfold QG.Scalar.Geometry.NativeGaussianComparison.average corrected
    rw [integral_sub hBi (hCi.const_mul _), integral_const_mul]
    ring
  rw [hSplit]
  have hCavg : ‖ε ^ 2 * (QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε C z - C z)‖ ≤
      ε ^ 2 * (ε ^ 2 * ((L : ℝ) * P.d)) := by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left hAvgC (sq_nonneg ε)
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hBavg hCavg)
    _ = _ := by unfold L; push_cast; ring

set_option backward.isDefEq.respectTransparency false in
/-- A uniform bound on the fourth derivative of the pre-projection mesh
symbol gives the quartic price after the exact one-contraction subtraction. -/
theorem regularCoherentIntegral_compact_trace_bias {H : Hilbert} (S : Sectors H) (P : DS.Modes)
    {scale : ℝ} (hscale : scale ≠ 0) (B : MeshSpace P → ℝ) (hB : ContDiff ℝ 4 B)
    (hcomp : HasCompactSupport B) {M : ℝ≥0}
    (hM : ∀ z, ‖iteratedFDeriv ℝ 4 B z‖ ≤ M) (h : ℝ) {f : Amp} (hf : Amplitude f) :
    let hB₂ : ContDiff ℝ 2 B := hB.of_le (by norm_num)
    let T := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P hscale hB₂ hcomp)
    let u := (S.fock h).D f (S.fock h).o
    ‖(⟪u, T u⟫_ℂ).re - B (scale⁻¹ • label P f)‖ ≤
      (scale⁻¹) ^ 4 * (M : ℝ) * (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2) := by
  intro hB₂ T u
  let ε := scale⁻¹
  let G (z : MeshSpace P) := B z - ε ^ 2 * regularModeLaplacian P B z
  have hAnti := regularCoherentIntegral_antiWick S P scale B
    (regularFitLocalSymbol_integrable P hscale hB₂ hcomp)
  have hDiag :
      (⟪u, T u⟫_ℂ).re = QG.Scalar.Geometry.NativeGaussianComparison.average (gaussian P) ε G (ε • label P f) :=
    antiWick_coherent_average (S.fock 1) P (S := G) hAnti hf
  have hG : G = corrected P B ε := by
    funext z
    unfold G corrected
    rw [regularModeLaplacian_eq_delta P hB₂]
  rw [hDiag, hG]
  exact regularTraceGaussian_corrected_bias P B hB hcomp hM ε (ε • label P f)

end QG.Scalar.Fields
