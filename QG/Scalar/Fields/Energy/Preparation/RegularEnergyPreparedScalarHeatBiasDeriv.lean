import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickJets
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differentiation of the ordinary-mode heat correction on the actual
compact scalar symbol. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff NNReal

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry
open NativeAntiWickCoherent NativeGaussianMoments NativeGaussianJets NativeHeatCorrection
open private contDiff_average_of_compactSupport from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickJets

set_option maxHeartbeats 1800000

private def heatBiasDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (B : E → ℝ) (z : E) : ℝ := fderiv ℝ B z u

private theorem heatBiasDirection_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E → ℝ} {k : ℕ∞ω} (hB : ContDiff ℝ (k + 1) B) (u : E) :
    ContDiff ℝ k (heatBiasDirection u B) :=
  (hB.fderiv_right le_rfl).clm_apply contDiff_const

private theorem heatBiasDirection_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E → ℝ} (hB : HasCompactSupport B) (u : E) :
    HasCompactSupport (heatBiasDirection u B) := by
  exact hB.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset ℝ u)

private theorem heatBiasDirection_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E → ℝ} (hB : ContDiff ℝ 2 B) (u v : E) :
    heatBiasDirection u (heatBiasDirection v B) =
      heatBiasDirection v (heatBiasDirection u B) := by
  funext z
  have hD : DifferentiableAt ℝ (fderiv ℝ B) z :=
    ((hB.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  have hEq (w a : E) : heatBiasDirection w (heatBiasDirection a B) z =
      fderiv ℝ (fderiv ℝ B) z w a := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt).comp z hD.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ a) ∘ fderiv ℝ B) z w = _
    rw [h.fderiv]
    rfl
  rw [hEq, hEq]
  exact hB.contDiffAt.isSymmSndFDerivAt (by simp) u v

/-- Directional differentiation commutes with the actual scalar
ordinary-mode Laplacian. -/
theorem regularModeLaplacian_direction (P : DS.Modes) {B : MeshSpace P → ℝ}
    (hB : ContDiff ℝ 3 B) (u : MeshSpace P) :
    heatBiasDirection u (regularModeLaplacian P B) =
      regularModeLaplacian P (heatBiasDirection u B) := by
  let a (i : Fin P.d) : MeshSpace P := PiLp.single 2 i 1
  let b (i : Fin P.d) : MeshSpace P := PiLp.single 2 i Complex.I
  let T (w : MeshSpace P) := heatBiasDirection w (heatBiasDirection w B)
  have hB₂ : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hT (w : MeshSpace P) : ContDiff ℝ 1 (T w) :=
    heatBiasDirection_contDiff (heatBiasDirection_contDiff hB w) w
  have hSum : Differentiable ℝ (fun z => ∑ i, (T (a i) z + T (b i) z)) :=
    (ContDiff.sum fun i _ => (hT (a i)).add (hT (b i))).differentiable one_ne_zero
  have hComm (w : MeshSpace P) :
      heatBiasDirection u (T w) =
        heatBiasDirection w (heatBiasDirection w (heatBiasDirection u B)) := by
    dsimp [T]
    rw [heatBiasDirection_comm (heatBiasDirection_contDiff hB w) u w,
      heatBiasDirection_comm hB₂ u w]
  funext z
  change fderiv ℝ ((1 / 4 : ℝ) • fun z => ∑ i, (T (a i) z + T (b i) z)) z u = _
  rw [fderiv_const_smul (hSum z), smul_apply, smul_eq_mul]
  unfold regularModeLaplacian
  congr 1
  rw [fderiv_fun_sum (fun i _ =>
    ((hT (a i)).add (hT (b i))).differentiable_one.differentiableAt)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_add ((hT (a i)).differentiable_one.differentiableAt)
    ((hT (b i)).differentiable_one.differentiableAt), add_apply]
  exact congrArg₂ (· + ·) (congrArg (fun f => f z) (hComm (a i)))
    (congrArg (fun f => f z) (hComm (b i)))

/-- Gaussian coherent averaging of the actual first heat-subtracted symbol. -/
private def regularHeatAverage (P : DS.Modes) (ε : ℝ) (B : MeshSpace P → ℝ) :
    MeshSpace P → ℝ :=
  NativeGaussianComparison.average (gaussian P) ε (corrected P B ε)

private theorem regularHeatAverage_contDiff (P : DS.Modes) {ε : ℝ} {B : MeshSpace P → ℝ}
    {k : ℕ} (hB : ContDiff ℝ (k + 2 : ℕ) B) (hBC : HasCompactSupport B) :
    ContDiff ℝ k (regularHeatAverage P ε B) :=
  contDiff_average_of_compactSupport (corrected_contDiff P hB ε)
    (corrected_compactSupport P hBC ε) ε

private theorem heatBiasDirection_corrected (P : DS.Modes) {B : MeshSpace P → ℝ}
    (hB : ContDiff ℝ 3 B) (ε : ℝ) (u : MeshSpace P) :
    heatBiasDirection u (corrected P B ε) =
      corrected P (heatBiasDirection u B) ε := by
  have hDelta : heatBiasDirection u (delta P B) = delta P (heatBiasDirection u B) := by
    rw [← regularModeLaplacian_eq_delta P (hB.of_le (by norm_num)),
      ← regularModeLaplacian_eq_delta P (heatBiasDirection_contDiff hB u)]
    exact regularModeLaplacian_direction P hB u
  have hB₁ := hB.of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  have hC : ContDiff ℝ 1 (delta P B) := delta_contDiff P (k := 1) hB
  funext z
  change fderiv ℝ (fun q => B q - ε ^ 2 • delta P B q) z u =
    heatBiasDirection u B z - ε ^ 2 * delta P (heatBiasDirection u B) z
  rw [fderiv_fun_sub (hB₁.differentiable one_ne_zero z)
    ((hC.const_smul (ε ^ 2)).differentiable one_ne_zero z),
    fderiv_fun_const_smul (hC.differentiable one_ne_zero z), sub_apply, smul_apply, smul_eq_mul]
  exact congrArg (fun f => heatBiasDirection u B z - ε ^ 2 * f z) hDelta

private theorem regularHeatAverage_direction (P : DS.Modes) {B : MeshSpace P → ℝ}
    (hB : ContDiff ℝ 3 B) (hBC : HasCompactSupport B) (ε : ℝ) (u : MeshSpace P) :
    heatBiasDirection u (regularHeatAverage P ε B) =
      regularHeatAverage P ε (heatBiasDirection u B) := by
  let G := corrected P B ε
  have hG : ContDiff ℝ 1 G := corrected_contDiff P (k := 1) hB ε
  have hGC : HasCompactSupport G := corrected_compactSupport P hBC ε
  obtain ⟨M₀,hM₀⟩ := hGC.exists_bound_of_continuous hG.continuous
  obtain ⟨M₁,hM₁⟩ := (hGC.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hG.continuous_fderiv (by simp))
  funext z
  change fderiv ℝ (NativeGaussianComparison.average (gaussian P) ε G) z u =
    NativeGaussianComparison.average (gaussian P) ε
      (corrected P (heatBiasDirection u B) ε) z
  rw [(average_hasFDerivAt (μ := gaussian P) hG hM₀ hM₁ ε z).fderiv,
    ← heatBiasDirection_corrected P hB ε u]
  have hInt : Integrable (fun ξ : MeshSpace P => fderiv ℝ G (z + ε • ξ)) (gaussian P) :=
    (integrable_const M₁).mono' ((hG.continuous_fderiv (by simp)).comp
      (show Continuous (fun ξ : MeshSpace P => z + ε • ξ) by fun_prop)).aestronglyMeasurable
      (.of_forall fun ξ => hM₁ (z + ε • ξ))
  exact ((ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hInt).symm

end QG.Scalar.Fields
