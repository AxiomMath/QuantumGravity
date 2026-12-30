import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBias
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasDeriv

/-! Fourth-order coherent bias at each fixed derivative order for the
actual compact prepared scalar middle. -/

noncomputable section

open MeasureTheory
open scoped ContDiff NNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAntiWickBias NativeAntiWickJets NativeHeatCorrection
open NativeGaussianMoments
open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private heatBiasDirection heatBiasDirection_contDiff heatBiasDirection_compact
  regularHeatAverage regularHeatAverage_contDiff regularHeatAverage_direction from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasDeriv

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

private def regularHeatBiasFactor (P : DS.Modes) : ℝ :=
  8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2

private theorem regularHeatAverage_jet_bias (P : DS.Modes) (ε : ℝ) (k : ℕ)
    {B : MeshSpace P → ℝ} (hB : ContDiff ℝ (k + 4 : ℕ) B) (hBC : HasCompactSupport B)
    {M : ℝ≥0} (hM : ∀ z, ‖iteratedFDeriv ℝ (k + 4) B z‖ ≤ M) (z : MeshSpace P) :
    ‖iteratedFDeriv ℝ k (regularHeatAverage P ε B - B) z‖ ≤
      ε ^ 4 * (M : ℝ) * regularHeatBiasFactor P := by
  induction k generalizing B M with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply, regularHeatAverage, regularHeatBiasFactor] using
      regularTraceGaussian_corrected_bias P B hB hBC hM ε z
  | succ k ih =>
    have hB₁ : ContDiff ℝ (k + 1 : ℕ) B := hB.of_le (by exact_mod_cast
      (show k + 1 ≤ (k + 1) + 4 by omega))
    have hB₃ : ContDiff ℝ 3 B := hB.of_le (by exact_mod_cast
      (show 3 ≤ (k + 1) + 4 by omega))
    have hW : ContDiff ℝ (k + 1 : ℕ) (regularHeatAverage P ε B) :=
      regularHeatAverage_contDiff P (ε := ε) (hB.of_le (by exact_mod_cast
        (show (k + 1) + 2 ≤ (k + 1) + 4 by omega))) hBC
    have hd : ContDiff ℝ k (fderiv ℝ (regularHeatAverage P ε B - B)) :=
      (hW.sub hB₁).fderiv_right (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))
    refine ContinuousMultilinearMap.opNorm_le_bound (by unfold regularHeatBiasFactor; positivity) ?_
    intro m
    let u := m (Fin.last k)
    let C := heatBiasDirection u B
    let N : ℝ≥0 := M * ‖u‖₊
    have hC : ContDiff ℝ (k + 4 : ℕ) C :=
      heatBiasDirection_contDiff (k := ((k + 4 : ℕ) : ℕ∞ω))
        (by exact_mod_cast hB) u
    have hNC (q : MeshSpace P) : ‖iteratedFDeriv ℝ (k + 4) C q‖ ≤ N := by
      refine (norm_iteratedFDeriv_clm_apply_const (c := u)
        (hB.fderiv_right (m := ((k + 4 : ℕ) : ℕ∞ω)) (by exact_mod_cast
          (show k + 4 + 1 ≤ (k + 1) + 4 by omega))).contDiffAt le_rfl).trans ?_
      rw [norm_iteratedFDeriv_fderiv, mul_comm ‖u‖, show k + 4 + 1 = (k + 1) + 4 by omega]
      change ‖iteratedFDeriv ℝ ((k + 1) + 4) B q‖ * ‖u‖ ≤ (N : ℝ)
      exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)
    have hDirection : (fun q => fderiv ℝ (regularHeatAverage P ε B - B) q u) =
        regularHeatAverage P ε C - C := by
      funext q
      rw [fderiv_sub
        (hW.differentiable (by exact_mod_cast Nat.succ_ne_zero k) q)
        (hB₁.differentiable (by exact_mod_cast Nat.succ_ne_zero k) q), sub_apply]
      exact congrArg (fun G => G q - C q) (regularHeatAverage_direction P hB₃ hBC ε u)
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply hd le_rfl (u := u), hDirection]
    refine ((iteratedFDeriv ℝ k (regularHeatAverage P ε C - C) z).le_opNorm (Fin.init m)).trans ?_
    calc
      _ ≤ (ε ^ 4 * (N : ℝ) * regularHeatBiasFactor P) *
          ∏ i, ‖Fin.init m i‖ :=
        mul_le_mul_of_nonneg_right (ih hC (heatBiasDirection_compact hBC u) hNC)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_castSucc]; simp only [Fin.init, N, NNReal.coe_mul, coe_nnnorm, u]; ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual prepared compact scalar middle enjoys quartic coherent
bias in the norm of every prescribed Fréchet jet. -/
theorem regularCoherentIntegral_compact_heat_jet_bias {H : Hilbert}
    (S : Sectors H) (P : DS.Modes) {scale : ℝ} (hscale : scale ≠ 0)
    (B : MeshSpace P → ℝ) (k : ℕ) (hB : ContDiff ℝ (k + 4 : ℕ) B)
    (hBC : HasCompactSupport B) {M : ℝ≥0}
    (hM : ∀ z, ‖iteratedFDeriv ℝ (k + 4) B z‖ ≤ M) :
    let hB₂ : ContDiff ℝ 2 B := hB.of_le (by exact_mod_cast (show 2 ≤ k + 4 by omega))
    let T := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P hscale hB₂ hBC)
    let W := middleExpectation (S.fock 1) P T scale⁻¹
    ContDiff ℝ k W ∧ ∀ z,
      ‖iteratedFDeriv ℝ k (W - B) z‖ ≤
        (scale⁻¹) ^ 4 * (M : ℝ) *
          (8 * Real.exp 1 * ((P.d : ℝ) + 1) ^ 2 / 6 + (P.d : ℝ) ^ 2 / 2) := by
  intro hB₂ T W
  let ε := scale⁻¹
  let G (z : MeshSpace P) := B z - ε ^ 2 * regularModeLaplacian P B z
  have hT := regularCoherentIntegral_antiWick S P scale B
    (regularFitLocalSymbol_integrable P hscale hB₂ hBC)
  have hG : G = corrected P B ε := by
    funext z
    unfold G corrected
    rw [regularModeLaplacian_eq_delta P hB₂]
  have hW : W = regularHeatAverage P ε B := by
    funext z
    change (⟪(S.fock 1).D (P.vector (ε⁻¹ • z)) (S.fock 1).o,
      T ((S.fock 1).D (P.vector (ε⁻¹ • z)) (S.fock 1).o)⟫_ℂ).re = _
    rw [antiWick_coherent_average (S.fock 1) P (S := G) hT (vector_valid P _),
      label_vector, smul_smul, mul_inv_cancel₀ (inv_ne_zero hscale), one_smul, hG]
    rfl
  rw [hW]
  exact ⟨regularHeatAverage_contDiff P (hB.of_le (by exact_mod_cast
    (show k + 2 ≤ k + 4 by omega))) hBC, regularHeatAverage_jet_bias P ε k hB hBC hM⟩

end QG.Scalar.Fields
