import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWick

/-! Finite-order coefficient bias for the compact selected symbol. -/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open NativeAntiWickCoherent NativeAntiWickBias NativeAntiWickJets
open NativeGaussianComparison NativeGaussianJets NativeGaussianMoments

open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent
open private gaussian_integrable_sq from QG.Scalar.Geometry.CalibrationNative.NativeGaussianMoments

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

section Average

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]

omit [CompleteSpace V] in
private theorem continuous_average_of_compactSupport {B : E → V}
    (hB : Continuous B) (hK : HasCompactSupport B) (ε : ℝ) :
    Continuous (NativeGaussianComparison.average μ ε B) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuous hB
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply continuousAt_of_dominated (μ := μ) (bound := fun _ => M)
  · exact Eventually.of_forall fun x =>
      (hB.comp (show Continuous (fun ξ : E => x + ε • ξ) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun ξ => hM (x + ε • ξ)
  · exact integrable_const M
  · exact Eventually.of_forall fun ξ =>
      (hB.comp (show Continuous (fun x : E => x + ε • ξ) by fun_prop)).continuousAt

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedFDeriv_average_of_compactSupport {B : E → V} {k : ℕ}
    (hB : ContDiff ℝ k B) (hK : HasCompactSupport B) (ε : ℝ) :
    iteratedFDeriv ℝ k (NativeGaussianComparison.average μ ε B) = NativeGaussianComparison.average μ ε (iteratedFDeriv ℝ k B) := by
  induction k with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, NativeGaussianComparison.average]
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuous hB.continuous
    have hi : Integrable (fun ξ => B (x + ε • ξ)) μ :=
      (integrable_const M).mono' (hB.continuous.comp
        (show Continuous (fun ξ : E => x + ε • ξ) by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => hM (x + ε • ξ))
    exact ((continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi).symm
  | succ k ih =>
    have hk : (k : ℕ∞ω) ≤ k + 1 := by exact_mod_cast Nat.le_succ k
    have hJet : ContDiff ℝ 1 (iteratedFDeriv ℝ k B) :=
      hB.iteratedFDeriv_right (by simp [Nat.cast_succ, add_comm])
    have hJetC : HasCompactSupport (iteratedFDeriv ℝ k B) := hK.iteratedFDeriv k
    obtain ⟨M,hM⟩ := hJetC.exists_bound_of_continuous hJet.continuous
    have hNextC : HasCompactSupport (iteratedFDeriv ℝ (k + 1) B) := hK.iteratedFDeriv (k + 1)
    have hNext : Continuous (iteratedFDeriv ℝ (k + 1) B) :=
      hB.continuous_iteratedFDeriv (by rfl)
    obtain ⟨N,hNextBound⟩ := hNextC.exists_bound_of_continuous hNext
    have hN (x : E) : ‖fderiv ℝ (iteratedFDeriv ℝ k B) x‖ ≤ N := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hNextBound x
    funext x
    have hD := average_hasFDerivAt (μ := μ) hJet hM hN ε x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (hB.of_le hk), hD.fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm
    change e (∫ ξ, fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ) ∂μ) = _
    let resultGroup : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) V) :=
      ContinuousMultilinearMap.normedAddCommGroup
    let inputGroup : NormedAddCommGroup (E [×k]→L[ℝ] V) := ContinuousMultilinearMap.normedAddCommGroup'
    let derivativeGroup : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] V) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let toJet : (E →L[ℝ] E [×k]→L[ℝ] V) ≃ₗᵢ[ℝ] (E [×k + 1]→L[ℝ] V) := e
    exact (@LinearIsometry.integral_comp_comm E (E →L[ℝ] E [×k]→L[ℝ] V)
      (E [×k + 1]→L[ℝ] V) _ μ ℝ _ derivativeGroup _ resultGroup _ _ _ _ _
      toJet.toLinearIsometry (fun ξ => fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ))).symm

private theorem contDiff_average_of_compactSupport {B : E → V} {k : ℕ}
    (hB : ContDiff ℝ k B) (hK : HasCompactSupport B) (ε : ℝ) :
    ContDiff ℝ k (NativeGaussianComparison.average μ ε B) := by
  apply contDiff_nat_iff_continuous_differentiable.mpr
  constructor
  · intro j hj
    have hBj := hB.of_le (show (j : ℕ∞ω) ≤ k by exact_mod_cast hj)
    rw [iteratedFDeriv_average_of_compactSupport hBj hK]
    exact continuous_average_of_compactSupport hBj.continuous_iteratedFDeriv'
      (hK.iteratedFDeriv j) ε
  · intro j hj
    have hBj := hB.of_le (show (j : ℕ∞ω) ≤ k by exact_mod_cast hj.le)
    have hJet : ContDiff ℝ 1 (iteratedFDeriv ℝ j B) :=
      hB.iteratedFDeriv_right (by
        exact_mod_cast (show 1 + j ≤ k by omega))
    rw [iteratedFDeriv_average_of_compactSupport hBj hK]
    have hJetC : HasCompactSupport (iteratedFDeriv ℝ j B) := hK.iteratedFDeriv j
    obtain ⟨M,hM⟩ := hJetC.exists_bound_of_continuous hJet.continuous
    have hNextC : HasCompactSupport (iteratedFDeriv ℝ (j + 1) B) := hK.iteratedFDeriv (j + 1)
    have hNext : Continuous (iteratedFDeriv ℝ (j + 1) B) :=
      hB.continuous_iteratedFDeriv (by exact_mod_cast hj)
    obtain ⟨N,hNextBound⟩ := hNextC.exists_bound_of_continuous hNext
    have hN (x : E) : ‖fderiv ℝ (iteratedFDeriv ℝ j B) x‖ ≤ N := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hNextBound x
    exact fun x => (average_hasFDerivAt hJet hM hN ε x).differentiableAt

end Average

/-- The Gaussian derivative comparison applies at order k to the very same compact C^(k+2)
symbol and ordinary-mode heat correction. -/
theorem regularCoherentIntegral_compact_middle_jet_bias {H : Hilbert}
    (S : Sectors H) (P : DS.Modes) {scale : ℝ} (hscale : scale ≠ 0)
    (b : MeshSpace P → ℝ) (k : ℕ) (hb : ContDiff ℝ ((k : ℕ∞ω) + 2) b)
    (hbc : HasCompactSupport b) :
    let hb₂ : ContDiff ℝ 2 b := hb.of_le (by exact le_add_of_nonneg_left zero_le)
    let T := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P hscale hb₂ hbc)
    let W := middleExpectation (S.fock 1) P T scale⁻¹
    ContDiff ℝ k W ∧ ∃ (M : ℝ≥0) (N : ℝ),
      (∀ z, ‖iteratedFDeriv ℝ (k + 2) b z‖ ≤ M) ∧
      (∀ z, ‖iteratedFDeriv ℝ k (regularModeLaplacian P b) z‖ ≤ N) ∧
      ∀ z, ‖iteratedFDeriv ℝ k (fun q => W q - b q) z‖ ≤
        (scale⁻¹) ^ 2 * ((M : ℝ) * P.d + N) := by
  intro hb₂ T W
  let C := regularModeLaplacian P b
  let ε := scale⁻¹
  let symbol (z : MeshSpace P) := b z - ε ^ 2 • C z
  have hT := regularCoherentIntegral_antiWick S P scale b
    (regularFitLocalSymbol_integrable P hscale hb₂ hbc)
  have hW : W = NativeGaussianComparison.average (gaussian P) ε symbol := by
    funext z
    change (⟪(S.fock 1).D (P.vector (ε⁻¹ • z)) (S.fock 1).o,
      T ((S.fock 1).D (P.vector (ε⁻¹ • z)) (S.fock 1).o)⟫_ℂ).re = _
    rw [antiWick_coherent_average (S.fock 1) P (S := symbol) hT (vector_valid P _),
      label_vector, smul_smul, mul_inv_cancel₀ (inv_ne_zero hscale), one_smul]
  have hC : ContDiff ℝ k C := regularModeLaplacian_contDiff P hb
  have hCC : HasCompactSupport C := regularModeLaplacian_hasCompactSupport P hbc
  have hBk : ContDiff ℝ k b := hb.of_le (by exact le_self_add)
  have hSym : ContDiff ℝ k symbol := hBk.sub (hC.const_smul (ε ^ 2))
  have hSymC : HasCompactSupport symbol := hbc.sub (hCC.smul_left (f := fun _ => ε ^ 2))
  have hSmooth : ContDiff ℝ k W := hW.symm ▸ contDiff_average_of_compactSupport hSym hSymC ε
  have hB₂ : ContDiff ℝ 2 (iteratedFDeriv ℝ k b) := hb.iteratedFDeriv_right (by rw [add_comm])
  have hB₁ : ContDiff ℝ 1 (iteratedFDeriv ℝ (k + 1) b) :=
    hb.iteratedFDeriv_right (by simp [Nat.cast_succ, add_left_comm, one_add_one_eq_two])
  obtain ⟨U,hU⟩ := (hbc.iteratedFDeriv (𝕜 := ℝ) (k+2)).exists_bound_of_continuous
    ((show ContDiff ℝ (↑(k + 2) : ℕ∞ω) b by exact_mod_cast hb).continuous_iteratedFDeriv')
  obtain ⟨N,hN⟩ := (hCC.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous hC.continuous_iteratedFDeriv'
  let M : ℝ≥0 := ⟨U,(norm_nonneg _).trans (hU 0)⟩
  have hLip : LipschitzWith M (fderiv ℝ (iteratedFDeriv ℝ k b)) := by
    have hNext : LipschitzWith M (iteratedFDeriv ℝ (k + 1) b) :=
      lipschitzWith_of_nnnorm_fderiv_le (hB₁.differentiable one_ne_zero) fun z => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
        exact hU z
    rw [fderiv_iteratedFDeriv (n := k)]
    simpa only [one_mul] using
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => MeshSpace P) ℝ).isometry.lipschitzWith.comp hNext
  have hEq : iteratedFDeriv ℝ k symbol =
      fun z => iteratedFDeriv ℝ k b z - ε ^ 2 • iteratedFDeriv ℝ k C z := by
    funext z
    change iteratedFDeriv ℝ k (b - (fun _ : MeshSpace P => ε ^ 2) • C) z = _
    rw [iteratedFDeriv_sub_apply hBk.contDiffAt (((contDiff_const (c := ε ^ 2)).smul hC).contDiffAt)]
    change _ - iteratedFDeriv ℝ k (ε ^ 2 • C) z = _
    rw [iteratedFDeriv_const_smul_apply hC.contDiffAt]
  refine ⟨hSmooth,M,N,hU,hN,fun z => ?_⟩
  change ‖iteratedFDeriv ℝ k (W - b) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply hSmooth.contDiffAt hBk.contDiffAt, hW,
    iteratedFDeriv_average_of_compactSupport hSym hSymC, hEq]
  have hBias := heatCorrected_average_le (iteratedFDeriv ℝ k b) (iteratedFDeriv ℝ k C)
    (hB₂.differentiable (by norm_num)) hLip hC.continuous_iteratedFDeriv' hN
    (gaussian_integrable_norm P) (gaussian_integrable_sq P) (gaussian_mean P) ε z
  simpa only [gaussian_secondMoment, smul_eq_mul] using hBias

end QG.Scalar.Fields
