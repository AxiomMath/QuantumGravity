import QG.Scalar.Measurements.Area.Traces.RadialAlgebra
import QG.Scalar.Measurements.Area.Traces.TensorGram
import QG.Scalar.Measurements.Area.Traces.RadialPlancherel

/-! Radial support, complex Gram and energy for every scalar or tensor mode. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Interval Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

open private profile_bound from QG.Scalar.Measurements.Area.Traces.RadialGram
open private tensor_eq_forward from QG.Scalar.Measurements.Area.Traces.TensorGram
open private smoothList_mode_data smoothList_band_order tensorT_contDiff from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem lower_preserves_support (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > b, f r = 0) :
    (∀ r ≤ 0, lower k f r = 0) ∧ (∀ r > b, lower k f r = 0) :=
  ⟨fun _ hr => lower_zero_of_nonpos k h₀ hr, fun _ hr => lower_zero_above k hk hb hB hr⟩

private theorem lowerAll_preserves_support (k : ℕ) {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > b, f r = 0) :
    (∀ r ≤ 0, lowerAll k f r = 0) ∧ (∀ r > b, lowerAll k f r = 0) := by
  induction k generalizing f with
  | zero => exact ⟨h₀, hB⟩
  | succ k ih =>
    obtain ⟨h₀', hB'⟩ := lower_preserves_support (k+1) (by omega) hb h₀ hB
    exact ih h₀' hB'

private theorem lowerAboveOne_preserves_support (n : ℕ) {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > b, f r = 0) :
    (∀ r ≤ 0, lowerAboveOne n f r = 0) ∧ (∀ r > b, lowerAboveOne n f r = 0) := by
  induction n generalizing f with
  | zero => exact ⟨h₀, hB⟩
  | succ n ih =>
    obtain ⟨h₀', hB'⟩ := lower_preserves_support (n+2) (by omega) hb h₀ hB
    exact ih h₀' hB'

private theorem original_compact {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (j : ModeIndex) : HasCompactSupport (Y j) := by
  obtain ⟨K, hK, _, hsub⟩ := hY.1
  exact hK.of_isClosed_subset (isClosed_tsupport _) (hsub j)

private theorem tensor_continuous_bounded {f : ℝ → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) {a : ℝ} (ha : 0 < a)
    (hA : ∀ r ≤ a, f r = 0) (hf₁ : ContDiff ℝ 1 f) :
    Continuous (tensorT f) ∧ ∀ r, ‖tensorT f r‖ ≤ 3*M := by
  constructor
  · exact (tensorT_contDiff hf₁ ha hA).continuous
  · rw [tensor_eq_forward hf hM (hA 0 ha.le)]
    exact profile_bound (-1) hM

private theorem lowerAll_tensor_eq (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) {a b : ℝ} (ha : 0 < a)
    (hA : ∀ r ≤ a, f r = 0) (hB : ∀ r ≥ b, f r = 0) :
    lowerAll (n+1) (tensorT f) = lowerAboveOne n f := by
  obtain ⟨hc, hbd⟩ := tensor_continuous_bounded hf.continuous hM ha hA hf
  rw [lowerAll_succ_eq n hc hbd, lower_one_tensorT hf.continuous (fun t ht => hA t (ht.trans ha.le)) hB]

theorem transformed_continuous_bounded {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (j : ModeIndex) : Continuous (transformShape Y j) ∧ ∃ M : ℝ, ∀ t, ‖transformShape Y j t‖ ≤ M := by
  obtain ⟨hf, hA, _⟩ := smoothList_mode_data hY j
  obtain ⟨M, hM⟩ := (original_compact hY j).exists_bound_of_continuous hf.continuous
  by_cases hj : j.type = .scalar
  · simpa only [transformShape, hj, ite_true] using
      (show Continuous (Y j) ∧ ∃ M : ℝ, ∀ t, ‖Y j t‖ ≤ M from ⟨hf.continuous, M, hM⟩)
  · have h := tensor_continuous_bounded hf.continuous hM (smoothList_band_order I).1 hA hf
    simpa only [transformShape, hj, ite_false] using
      (show Continuous (tensorT (Y j)) ∧ ∃ M : ℝ, ∀ t, ‖tensorT (Y j) t‖ ≤ M from ⟨h.1, 3*M, h.2⟩)

theorem transformed_lowerAll_data {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (j : ModeIndex) :
    let u := lowerAll j.degree (transformShape Y j)
    GramData u ∧ (∀ t ≤ 0, u t = 0) ∧ (∀ t > I.B, u t = 0) := by
  dsimp only
  obtain ⟨hf, hA, hB⟩ := smoothList_mode_data hY j
  obtain ⟨ha, hab⟩ := smoothList_band_order I
  have hs := original_compact hY j
  have hg := gramData_of_smooth_compact (contDiff_infty.mpr (hY.2.1 j)) hs
  have h₀ (t : ℝ) (ht : t ≤ 0) := hA t (ht.trans ha.le)
  have hB' (t : ℝ) (ht : t > I.B) := hB t ht.le
  by_cases hj : j.type = .scalar
  · simp only [transformShape, hj, ite_true]
    exact ⟨hg.lowerAll j.degree, lowerAll_preserves_support j.degree (ha.trans hab).le h₀ hB'⟩
  · have hj' : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
    obtain ⟨M, hM⟩ := hg.bound
    simp only [transformShape, hj, ite_false, hn]
    rw [lowerAll_tensor_eq n hf hM ha hA hB]
    exact ⟨hg.lowerAboveOne n, lowerAboveOne_preserves_support n (ha.trans hab).le h₀ hB'⟩

theorem transformed_lowerAll_gram {Y Z : Profile} {I : Band}
    (hY : smoothList Y I.range) (hZ : smoothList Z I.range) (j : ModeIndex) :
    radialGram (lowerAll j.degree (transformShape Y j)) (lowerAll j.degree (transformShape Z j)) =
      radialGram (transformShape Y j) (transformShape Z j) := by
  obtain ⟨hY₁, hYA, hYB⟩ := smoothList_mode_data hY j
  obtain ⟨hZ₁, hZA, hZB⟩ := smoothList_mode_data hZ j
  obtain ⟨ha, hab⟩ := smoothList_band_order I
  have hYs := original_compact hY j
  have hZs := original_compact hZ j
  have hYsmooth := contDiff_infty.mpr (hY.2.1 j)
  have hZsmooth := contDiff_infty.mpr (hZ.2.1 j)
  have hG := gramData_of_smooth_compact hYsmooth hYs
  have hH := gramData_of_smooth_compact hZsmooth hZs
  by_cases hj : j.type = .scalar
  · simpa only [transformShape, hj, ite_true] using lowerAll_radialGram j.degree hG hH
  · have hj' : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
    obtain ⟨M, hM⟩ := hG.bound
    obtain ⟨N, hN⟩ := hH.bound
    simp only [transformShape, hj, ite_false, hn]
    rw [lowerAll_tensor_eq n hY₁ hM ha hYA hYB, lowerAll_tensor_eq n hZ₁ hN ha hZA hZB,
      lowerAboveOne_radialGram n hG hH,
      tensorT_radialGram hYsmooth hZsmooth hYs hZs ha hab hYA hZA hYB hZB]

private theorem lowerAll_degreeData (k : ℕ) {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    RadialEnergyData 0 (lowerAll k f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (hf.lower (Nat.succ_pos k))

theorem transformed_lowerAll_frequency_energy {Y : Profile} {I : Band}
    (hY : smoothList Y I.range) (j : ModeIndex) :
    let u := lowerAll j.degree (transformShape Y j)
    let W := fun ξ => ξ^2 * ‖transform1 u ξ‖^2
    Integrable W ∧ (∫ ξ in Ioi (0 : ℝ), W ξ) = flatCone_modeEnergy (transformShape Y) j := by
  intro u W
  obtain ⟨hg, h₀, hB⟩ := transformed_lowerAll_data hY j
  have hD := lowerAll_degreeData _ (transformed_radialEnergyData hY j)
  have hb : 0 < I.B+1 := by linarith [(smoothList_band_order I).1, (smoothList_band_order I).2]
  have h := compact_positive_frequency_energy hb hg.continuous
    (hD.smooth.differentiableOn (by simp)) hg.integrable h₀
    (fun t ht => hB t (by linarith)) hD.derivSq
  exact ⟨h.1, h.2.trans (transformed_lowerAll_energy hY j)⟩

theorem transformed_realLinear {Y Z : Profile} {I : Band} (hY : smoothList Y I.range)
    (hZ : smoothList Z I.range) (a : ℝ) (j : ModeIndex) :
    transformShape (a • Y + Z) j = a • transformShape Y j + transformShape Z j := by
  by_cases hj : j.type = .scalar
  · simp [transformShape, hj]
  · funext x
    simp only [transformShape, hj, ite_false, tensorT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hYc := (hY.2.1 j 0).continuous.intervalIntegrable (μ := volume) 0 x
    have hZc := (hZ.2.1 j 0).continuous.intervalIntegrable (μ := volume) 0 x
    rw [intervalIntegral.integral_add (hYc.const_mul a) hZc, intervalIntegral.integral_const_mul]
    ring

theorem transformed_lowerAll_realLinear {Y Z : Profile} {I : Band}
    (hY : smoothList Y I.range) (hZ : smoothList Z I.range) (a : ℝ) (j : ModeIndex) :
    lowerAll j.degree (transformShape (a • Y + Z) j) =
      a • lowerAll j.degree (transformShape Y j) + lowerAll j.degree (transformShape Z j) := by
  obtain ⟨hYc, M, hM⟩ := transformed_continuous_bounded hY j
  obtain ⟨hZc, N, hN⟩ := transformed_continuous_bounded hZ j
  have hM' (r : ℝ) : ‖(a • transformShape Y j) r‖ ≤ |a| * M := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM r) (abs_nonneg _)
  rw [transformed_realLinear hY hZ a j, lowerAll_add _ (hYc.const_smul a) hZc hM' hN,
    lowerAll_smul]

end QG.Scalar.Measurements.Area.Cone
