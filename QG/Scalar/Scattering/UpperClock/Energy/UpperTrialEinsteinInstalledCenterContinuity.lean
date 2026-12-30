import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian

/-! Continuity and measurable coefficient inputs for the installed center Hessian. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private taper_abs localInput_integrable weakHilbert_coordinates
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private phaseRealMul phaseRealMul_ae deweightPhase deweight weakHilbert_eq_deweight
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace
private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Position := Lp V 2 (volume : Measure Space3)

private def cutWeight (R : ℝ) (k : Space3) : ℝ :=
  (Metric.closedBall (0 : Space3) R).indicator (fun q => 1 + ‖q‖ ^ 2) k

private theorem cutWeight_measurable (R : ℝ) : Measurable (cutWeight R) :=
  (measurable_const.add (measurable_norm.pow_const 2)).indicator measurableSet_closedBall

private theorem cutWeight_bound (R : ℝ) (k : Space3) : |cutWeight R k| ≤ 1 + R ^ 2 := by
  by_cases h : k ∈ Metric.closedBall (0 : Space3) R
  · have hk : ‖k‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using h
    rw [cutWeight, indicator_of_mem h, abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hk 2)
  · rw [cutWeight, indicator_of_notMem h, abs_zero]
    positivity

private theorem cutWeight_recovers {y : Amp} (hy : X 2 y) {R : ℝ}
    (hCut : ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R → y k = 0) :
    phaseRealMul (cutWeight_measurable R) (cutWeight_bound R) (weakHilbert (trialStrongPoint hy)) =
      phaseEquiv.symm (trialStrongPoint hy).val := by
  ext i : 2
  filter_upwards [phaseRealMul_ae (cutWeight_measurable R) (cutWeight_bound R)
      (weakHilbert (trialStrongPoint hy)) i,
    weakHilbert_coordinates hy i, coordinates_ae hy i, hCut] with k h₁ h₂ h₃ h₄
  change _ = coordinates 2 y i k
  rw [h₁, h₂, h₃]
  by_cases h : k ∈ Metric.closedBall (0 : Space3) R
  · rw [cutWeight, indicator_of_mem h]
    simp only [weightedAmp, xWeight, bracket, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2),
      Pi.smul_apply, Complex.real_smul]
  · rw [cutWeight, indicator_of_notMem h]
    simp [xWeight, weightedAmp, h₄ h]

private theorem centerMultiply_continuous {η : Space3 → ℝ} {A : ℝ}
    (hη : UniformContinuous η)
    {B : ℝ} (hf : ∀ b, trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b) B)
    (p : Position) : Continuous (fun b => trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b) p) := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  let M := ‖p‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let e := ε / M
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.mp hη e (div_pos hε hM)
  let D := |A⁻¹| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨δ / D, div_pos hδ hD, ?_⟩
  intro b' hb'
  rw [dist_eq_norm]
  have hnorm : ‖trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b') p -
      trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b) p‖ ≤ e * ‖p‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b') p)
      (trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b) p),
      trialEinsteinCenterMultiply_ae (hf b') p, trialEinsteinCenterMultiply_ae (hf b) p]
        with x hsub h₁ h₂
    rw [hsub, Pi.sub_apply, h₁, h₂, ← sub_smul, norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_of_lt
    change dist (η (A⁻¹ • (x-b'))) (η (A⁻¹ • (x-b))) < e
    apply hU
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have harg : x - b' - (x - b) = b - b' := by abel
    rw [harg, norm_sub_rev, ← dist_eq_norm]
    calc
      _ ≤ D * dist b' b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < δ := by simpa only [mul_comm D] using (lt_div_iff₀ hD).mp hb'
  refine hnorm.trans_lt ?_
  have hp : ‖p‖ < M := by dsimp [M]; linarith
  exact (mul_lt_mul_of_pos_left hp (div_pos hε hM)).trans_eq (div_mul_cancel₀ _ hM.ne')

/-- The installed localized phase is continuous in the strong chart at each
cutoff. Only the proof of continuity uses the radius through the cut weight. -/
theorem trialEinsteinInstalledLocalizer_continuous
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (z : E) :
    Continuous (fun b => L.localize b z) := by
  obtain ⟨B, _, hBump⟩ := trialEinsteinPositionBump_multiplier_uniform hη hηc hη₀
  have hg : Measurable (fun y : Space3 => η (A⁻¹ • y)) :=
    hη.continuous.measurable.comp (by fun_prop)
  have hgi : Integrable (fun y : Space3 => η (A⁻¹ • y)) :=
    (hη.continuous.integrable_of_hasCompactSupport hηc).comp_smul
      (inv_ne_zero (zero_lt_one.trans_le hA).ne')
  let U := trialEinsteinTaperedPosition hθ (taper_abs hθ₁)
  let V' := trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)
  have hC := centerMultiply_continuous (hηc.uniformContinuous_of_continuous hη.continuous)
    (hBump A hA) (U (weakHilbert z))
  have hWeak : Continuous (fun b => weakHilbert (L.localize b z)) := by
    refine (hilbertFreeSpace.starProjection.continuous.comp (V'.adjoint.continuous.comp hC)).congr ?_
    intro b
    exact (trialEinsteinInstalledLocalizer_eq L hg (fun y => hη₀ _) hgi hθ hθ₁ hθR hθ' hθ'₁ b
      (hBump A hA b) z).symm
  let J := phaseRealMul (cutWeight_measurable R) (cutWeight_bound R)
  have hEq (b : Space3) : phaseEquiv (J (weakHilbert (L.localize b z))) = (L.localize b z).val := by
    obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
    have hz : trialStrongPoint hy = z := Subtype.ext he
    obtain ⟨hy', hy'z, hCut⟩ := L.localize_apply b hy
    rw [← hz, ← hy'z, cutWeight_recovers hy' hCut, phaseEquiv.apply_symm_apply]
  have hc := (phaseEquiv.continuous.comp (J.continuous.comp hWeak)).congr hEq
  exact hc.subtype_mk (fun b => (L.localize b z).property)

/-- The original position wave has a continuous Fourier representative at
every center because the input taper has finite volume support. -/
theorem trialEinsteinInstalledWave_continuous
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) (z : E) :
    Continuous (fun b => L.wave b z) := by
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  have hz : trialStrongPoint hy = z := Subtype.ext he
  rw [← hz]
  apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun b : Space3 => (L.wave b (trialStrongPoint hy)).ofLp i)
  simp only [L.wave_apply]
  let f (k : Space3) := (θ k : ℂ) * y k i
  have hf : Integrable f := (localInput_integrable hθ hθ₁ hθR (weakHilbert (trialStrongPoint hy)) i).congr
    ((weakHilbert_coordinates hy i).mono fun k hk => congrArg ((θ k : ℂ) * ·) hk)
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun k => ‖f k‖)
  · intro b
    have hC : Continuous (fun k : Space3 => cis ⟪b,k⟫_ℝ) := by unfold cis; fun_prop
    exact hC.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro b
    exact Eventually.of_forall fun k => by rw [norm_mul, norm_cis_delay, one_mul]
  · exact hf.norm
  · exact Eventually.of_forall fun k => by unfold cis; fun_prop

open private centerPair_apply intensity localDensity localDensityDeriv
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private trialFreeColumnEnergy_analytic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylor

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem trialEinsteinCenterHessian_continuous (c : Constants) {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hU : ∀ z : E, Continuous (fun b => L.wave b z))
    (hK : ∀ z : E, Continuous (fun b => L.localize b z))
    (N : ℕ) (β : ℝ) (x v w : E) :
    Continuous (fun b => trialEinsteinCenterHessian L c N β x b v w) := by
  let f := trialEinsteinDensity c N β
  have hA : AnalyticOnNhd ℝ f univ := by
    intro z _
    let U := trialDeweightCoordinates.comp freeSpace.subtypeL
    have hE : AnalyticAt ℝ strongFree z := (trialFreeColumnEnergy_analytic (U z)).comp (U.analyticAt z)
    have hR : AnalyticAt ℝ (remainderCut c N) z := trialTaylorCutoff_analytic _ _ _
    exact hE.mul (hR.add (analyticAt_const.mul hE))
  have hF : ContDiff ℝ 2 f := hA.contDiff
  have hF₁ : ContDiff ℝ 1 (fderiv ℝ f) := hF.fderiv_right (by norm_num)
  have hF₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hF₁.fderiv_right (by norm_num)
  have hR := hF.continuous.comp (hK x)
  have hR₁ (u : E) : Continuous (fun b => localDensityDeriv c N β (L.localize b) x u) := by
    have he (b : Space3) : localDensityDeriv c N β (L.localize b) x u =
        fderiv ℝ f (L.localize b x) (L.localize b u) := by
      rw [(trialEinsteinDensity_hasFDerivAt c N β (L.localize b x)).fderiv]
      rfl
    exact (((hF₁.continuous.comp (hK x)).clm_apply (hK u))).congr (fun b => (he b).symm)
  have hR₂ := ((hF₂.continuous.comp (hK x)).clm_apply (hK v)).clm_apply (hK w)
  have hI : Continuous (fun b => intensity (L.wave b) x) := (hU x).norm.pow 2
  have hPair (u z : E) : Continuous (fun b => 2 * ⟪L.wave b u, L.wave b z⟫_ℝ) :=
    continuous_const.mul ((hU u).inner (hU z))
  refine (((hI.mul hR₂).add ((hPair x v).mul (hR₁ w))).add (hR.mul (hPair v w))).add
    ((hR₁ v).mul (hPair x w)) |>.congr ?_
  intro b
  rw [trialEinsteinCenterHessian_apply, centerPair_apply, centerPair_apply, centerPair_apply]
  rfl

/-- The coefficient integral identifies the actual center-mass Hessian from
center continuity, the strong localization bound, and the two wave slots. -/
theorem trialEinsteinCenterMass_hessian_of_continuous (c : Constants)
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hU : ∀ z : E, Continuous (fun b => L.wave b z))
    (hK : ∀ z : E, Continuous (fun b => L.localize b z))
    {M D : ℝ} (hStrong : ∀ b, ‖L.localize b‖ ≤ M)
    (hI : ∀ v w : E, Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖))
    (hWave : ∀ v w : E, (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ D * ‖v‖ * ‖w‖)
    (N : ℕ) (β : ℝ) (x v w : E) :
    fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) x v w =
      ∫ b, trialEinsteinCenterHessian L c N β x b v w :=
  (trialEinsteinCenterMass_fderiv_of_centerContractions L c N β hStrong hI hWave
    (fun n _ u => (trialEinsteinCenterTerm_continuous L c hU hK n u).aestronglyMeasurable)
    (fun u => (trialEinsteinCenterBias_continuous L hU hK β u).aestronglyMeasurable) x v w).2

end QG.Scalar.Scattering
