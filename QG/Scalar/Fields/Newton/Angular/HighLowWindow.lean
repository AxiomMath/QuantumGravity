import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledWindow
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! Weak norms of both Cartesian derivatives of the installed position window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Canonical.BH.RegularFlow Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private localizedWave_factor localizedWave_normalize multiplier_normalize
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledPositionWindow
open private evaluation_profile eval_norm strongPoint_congr
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private X_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

private abbrev E := ↥freeSpace
private abbrev First := Space3 →L[ℝ] ℝ
private abbrev Second := Space3 →L[ℝ] First
private abbrev PhaseJet := Space3 →L[ℝ] E
private local instance : NormedAddCommGroup PhaseJet := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseJet := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Second := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Second := ContinuousLinearMap.toNormedSpace

private theorem window_weak {g θ θ' : Space3 → ℝ} {R : ℝ}
    (hg : Measurable g) (hgi : Integrable g)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) {B : ℝ} (hB : 0 < B) (hf : trialEinsteinMultiplierBound (fun z => g (z-b)) B)
    {y : Amp} (hy : X 2 y) (hy' : X 2 (trialLocalizedWave g θ θ' b y)) :
    weakNorm (trialStrongPoint hy') ≤ B * weakNorm (trialStrongPoint hy) := by
  let g₀ (z : Space3) := B⁻¹ * g z
  have hF := multiplier_normalize hB hf
  have hG (z : Space3) : |g₀ z| ≤ 1 := by
    simpa only [add_sub_cancel_right] using (hF.2.2 (z+b)).1
  have hZ : X 2 (B • y) := Geometry.x_smul B hy
  have he : trialLocalizedWave g₀ θ θ' b (B • y) = trialLocalizedWave g θ θ' b y :=
    localizedWave_normalize _ _ _ _ _ hB
  have hz' : X 2 (trialLocalizedWave g₀ θ θ' b (B • y)) := he ▸ hy'
  have hEq := localizedWave_factor (measurable_const.mul hg) hG (hgi.const_mul B⁻¹)
    hθ hθ₁ hθR hθ' hθ'₁ b hF hZ hz'
  let U := trialEinsteinTaperedPosition hθ (taper_abs hθ₁)
  let V := trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)
  let p := U (weakHilbert (trialStrongPoint hZ))
  let q := trialEinsteinCenterMultiply (fun z => g₀ (z-b)) p
  have hU : ‖U‖ ≤ 1 := trialEinsteinTaperedPosition_norm _ _
  have hV : ‖V.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialEinsteinTaperedPosition_norm _ _
  have hq : ‖q‖ ≤ ‖p‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [trialEinsteinCenterMultiply_ae hF p] with z hz
    change ‖q z‖ ≤ 1 * ‖p z‖
    rw [show q z = _ from hz, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hG (z-b)) (norm_nonneg _)
  change weakHilbert (trialStrongPoint hz') = hilbertFreeSpace.starProjection (V.adjoint q) at hEq
  rw [strongPoint_congr he hz' hy'] at hEq
  change ‖weakHilbert (trialStrongPoint hy')‖ ≤ B * ‖weakHilbert (trialStrongPoint hy)‖
  rw [hEq]
  calc
    _ ≤ ‖V.adjoint q‖ := hilbertFreeSpace.norm_starProjection_apply_le _
    _ ≤ ‖q‖ := (V.adjoint.le_opNorm q).trans
      ((mul_le_mul_of_nonneg_right hV (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ ‖p‖ := hq
    _ ≤ ‖weakHilbert (trialStrongPoint hZ)‖ := (U.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans_eq (one_mul _))
    _ = _ := by
      have hs : trialStrongPoint hZ = B • trialStrongPoint hy :=
        Subtype.ext (Geometry.coordinates_smul B hy)
      rw [hs, map_smul, norm_smul, Real.norm_of_nonneg hB.le]

/-- Restricting the output taper to the installed support preserves the
localizer, since its output is already supported on this ball. -/
private def restrictOutput {η θ θ' : Space3 → ℝ} {ℓ R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' ℓ R) :
    TrialEinsteinCenterOperators η θ ((Metric.closedBall (0 : Space3) R).indicator θ') ℓ R where
  wave := L.wave
  localize := L.localize
  wave_apply := L.wave_apply
  localize_apply := by
    intro b y hy
    obtain ⟨hz, he, hs⟩ := L.localize_apply b hy
    let S := Metric.closedBall (0 : Space3) R
    let g (p : Space3) := η (ℓ⁻¹ • p)
    have heq : trialLocalizedWave g θ θ' b y =ᵐ[volume]
        trialLocalizedWave g θ (S.indicator θ') b y := by
      filter_upwards [hs] with k hk
      by_cases h : k ∈ S
      · funext i
        have hEq : S.indicator θ' k = θ' k := indicator_of_mem h _
        unfold trialLocalizedWave
        rw [hEq]
      · rw [hk h]
        funext i
        simp only [trialLocalizedWave, indicator_of_notMem h, Complex.ofReal_zero, zero_mul,
          Finset.sum_const_zero, Pi.zero_apply]
    have hz' := X_ae hz heq
    refine ⟨hz', (Subtype.ext (QG.Canonical.SmallBranch.coordinates_congr hz' hz heq.symm)).trans he, ?_⟩
    filter_upwards [hs, heq] with k hk hk' h
    exact hk'.symm.trans (hk h)

/-- The installed window has two strong center derivatives. In the weak
physical norm they cost one and two inverse widths, and the value is a
weak contraction. The strong value bound is uniform over the tapers. -/
theorem high_low_window :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {y : Amp}, X 2 y →
      ∃ (q₁ : Space3 → Space3 →L[ℝ] E) (q₂ : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] E),
        let z := newtonPoint y
        let q := fun b => L.localize b z
        (∀ b, HasFDerivAt q (q₁ b) b) ∧ (∀ b, HasFDerivAt q₁ (q₂ b) b) ∧
        ∀ b, ‖q b‖ ≤ K * ‖z‖ ∧ weakNorm (q b) ≤ weakNorm z ∧
          (∀ v, weakNorm (q₁ b v) ≤ K * weakNorm z * ℓ⁻¹ * ‖v‖) ∧
          ∀ v w, weakNorm (q₂ b v w) ≤ K * weakNorm z * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ := by
  let η := trialPositionBump
  have hη : ContDiff ℝ 4 η := trialPositionBump_contDiff 4
  have hηc : HasCompactSupport η := positionBump_compactSupport
  have hη₁ : ContDiff ℝ 3 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  have hη₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ η)) := hη₁.fderiv_right (by norm_num)
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨M₁, hM₁, hProfile₁⟩ := evaluation_profile (hη₁.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
    (hηc.fderiv (𝕜 := ℝ))
  obtain ⟨M₂, hM₂, hProfile₂⟩ := evaluation_profile hη₂ ((hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let K := max K₀ (max M₁ M₂)
  refine ⟨K, hK₀.trans (le_max_left _ _), ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ y hy
  let S := Metric.closedBall (0 : Space3) R
  let θ₀ := S.indicator θ'
  let L₀ := restrictOutput L
  have hθ₀ : Measurable θ₀ := hθ'.indicator measurableSet_closedBall
  have hθ₀₁ (k : Space3) : θ₀ k ∈ Icc 0 1 := by
    by_cases h : k ∈ S
    · simpa only [θ₀, indicator_of_mem h] using hθ'₁ k
    · simp [θ₀, indicator_of_notMem h]
  have hθ₀R (k : Space3) (hk : k ∉ S) : θ₀ k = 0 := indicator_of_notMem hk _
  have hℓ₀ := zero_lt_one.trans_le hℓ
  obtain ⟨J⟩ := newton_window_position_jets L₀ hℓ₀ (trialPositionBump_contDiff 3)
    positionBump_compactSupport hθ hθ₁ hθR hθ₀ hθ₀₁ hθ₀R hy
  obtain ⟨_, hLoc⟩ := hInstalled L hℓ hθ hθ₁ hθR hθ' hθ'₁
  rw [newton_point_eq hy]
  refine ⟨J.first, J.second, J.first_rule, J.second_rule, ?_⟩
  intro b
  let x := trialStrongPoint hy
  have hInv : 0 < ℓ⁻¹ := inv_pos.mpr hℓ₀
  have hx := weakNorm_nonneg x
  refine ⟨(L.localize b).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right
      ((hLoc b).1.trans (le_max_left _ _)) (norm_nonneg _)), (hLoc b).2.2 x, ?_, ?_⟩
  · intro v
    by_cases hv : v = 0
    · subst v
      simp [weakNorm]
    let T : First →L[ℝ] ℝ := (-ℓ⁻¹) • ContinuousLinearMap.apply ℝ ℝ v
    have hT : ‖T‖ ≤ ℓ⁻¹ * ‖v‖ := by
      dsimp only [T]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hInv.le]
      exact mul_le_mul_of_nonneg_left (eval_norm v) hInv.le
    let g (p : Space3) := 1 * T (fderiv ℝ η (ℓ⁻¹ • p))
    have hgEq (p : Space3) : -fderiv ℝ (fun s : Space3 => η (ℓ⁻¹ • s)) p v = g p := by
      rw [fderiv_comp_smul]
      simp [g, T]
    obtain ⟨hg, hgi, hgb⟩ := hProfile₁ T hT hℓ (show |(1 : ℝ)| ≤ 1 by norm_num)
    obtain ⟨hy', hp⟩ := J.first_window b v
    have he := congrArg (fun f => trialLocalizedWave f θ θ₀ b y) (funext hgEq)
    have hg' : X 2 (trialLocalizedWave g θ θ₀ b y) := he ▸ hy'
    have h := window_weak hg hgi hθ hθ₁ hθR hθ₀ hθ₀₁ b
      (mul_pos (zero_lt_one.trans_le hM₁) (mul_pos hInv (norm_pos_iff.mpr hv))) (hgb b) hy hg'
    rw [← strongPoint_congr he hy' hg', hp] at h
    calc
      _ ≤ M₁ * (ℓ⁻¹ * ‖v‖) * weakNorm x := h
      _ = M₁ * weakNorm x * ℓ⁻¹ * ‖v‖ := by ring
      _ ≤ _ := by gcongr; exact (le_max_left M₁ M₂).trans (le_max_right K₀ _)
  · intro v w
    by_cases hv : v = 0
    · subst v
      simp [weakNorm]
    by_cases hw : w = 0
    · subst w
      simp [weakNorm]
    let Evals := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ First v)
    let T : Second →L[ℝ] ℝ := (ℓ⁻¹)^2 • Evals
    have hT : ‖T‖ ≤ (ℓ⁻¹)^2 * (‖v‖ * ‖w‖) := by
      dsimp only [T]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (eval_norm w) (eval_norm v) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    let g (p : Space3) := 1 * T (fderiv ℝ (fderiv ℝ η) (ℓ⁻¹ • p))
    have hgEq (p : Space3) :
        fderiv ℝ (fderiv ℝ (fun s : Space3 => η (ℓ⁻¹ • s))) p v w = g p := by
      have hBump : trialEinsteinPositionBump η ℓ 0 = (fun s : Space3 => η (ℓ⁻¹ • s)) := by
        funext s
        simp only [trialEinsteinPositionBump, sub_zero]
      have h := trialEinsteinPositionBump_fderiv₂ (hη.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)) ℓ 0 p
      rw [hBump, sub_zero] at h
      simpa [g, T, Evals] using congrArg (fun (Q : Second) => Q v w) h
    obtain ⟨hg, hgi, hgb⟩ := hProfile₂ T hT hℓ (show |(1 : ℝ)| ≤ 1 by norm_num)
    obtain ⟨hy', hp⟩ := J.second_window b v w
    have he := congrArg (fun f => trialLocalizedWave f θ θ₀ b y) (funext hgEq)
    have hg' : X 2 (trialLocalizedWave g θ θ₀ b y) := he ▸ hy'
    have hW := mul_pos (pow_pos hInv 2) (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hw))
    have h := window_weak hg hgi hθ hθ₁ hθR hθ₀ hθ₀₁ b
      (mul_pos (zero_lt_one.trans_le hM₂) hW) (hgb b) hy hg'
    rw [← strongPoint_congr he hy' hg', hp] at h
    calc
      _ ≤ M₂ * ((ℓ⁻¹)^2 * (‖v‖ * ‖w‖)) * weakNorm x := h
      _ = M₂ * weakNorm x * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr; exact (le_max_right M₁ M₂).trans (le_max_right K₀ _)

end QG.Scalar.Fields
