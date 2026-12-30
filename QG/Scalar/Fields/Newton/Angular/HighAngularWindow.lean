import QG.Scalar.Fields.Newton.Angular.HighConeBias
import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedColumnL2
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets

/-! At fixed stage a small incoming Fourier L¹ norm gives a uniformly
small localized strong norm at every spatial centre. -/

noncomputable section

open MeasureTheory Set Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private high_cone_weight from QG.Scalar.Fields.Newton.Angular.HighConeBias
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

private theorem bounded_component {R D : ℝ} {v : Amp} (hv : Amplitude v)
    (hR : ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R → v k = 0)
    (hD : 0 ≤ D) (h : ∀ k i, ‖v k i‖ ≤ D) :
    normAmp v ≤ Real.sqrt (volume.real (Metric.closedBall (0 : Space3) R) *
      (Fintype.card Component : ℝ)) * D := by
  let S := Metric.closedBall (0 : Space3) R
  let C := (Fintype.card Component : ℝ) * D^2
  have hI : Integrable (ScalarModel.sq v) :=
    integrable_finsetSum _ (fun i _ => (hv.1 i).norm.integrable_sq)
  have hV : Integrable (S.indicator (fun _ => C)) :=
    (integrableOn_const (isCompact_closedBall (0 : Space3) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hC : ∀ᵐ k ∂volume, ScalarModel.sq v k ≤ S.indicator (fun _ => C) k := by
    filter_upwards [hR] with k hk
    by_cases hS : k ∈ S
    · rw [indicator_of_mem hS]
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h k i) 2)).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    · simp [indicator_of_notMem hS,ScalarModel.sq,hk hS]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hD)).mp
  change normAmp v ^ 2 ≤ _
  rw [← energy_annuli_density_norm _ hv,mul_pow,Real.sq_sqrt (by positivity)]
  refine (integral_mono_ae hI hV hC).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  dsimp only [C]
  ring

/-- The constant may depend on the two fixed support parameters.
The weak radius on the right involves just the first taper. -/
theorem high_angular_window {θ θ' η : Space3 → ℝ} {A R : ℝ}
    (Z : TrialEinsteinCenterOperators η θ θ' A R) (hθ' : ∀ k, θ' k ∈ Icc 0 1) :
    ∃ C > (0:ℝ), ∀ {y : Amp} (hy : X 2 y) {M : ℝ}, 0 ≤ M →
      (∀ d, Integrable (fun k => ‖weightAmp θ y k d‖) ∧
        (∫ k, ‖weightAmp θ y k d‖) ≤ M) →
      ∀ b, weakNorm (Z.localize b (trialStrongPoint hy)) ≤ C * M ∧
        ‖Z.localize b (trialStrongPoint hy)‖ ≤ C * M := by
  let g := fun s => η (A⁻¹ • s)
  let W := trialFourierScale^2 * (∫ k, ‖g k‖)
  let K := (Fintype.card Component : ℝ) * (6 * W)
  let B := Real.sqrt (volume.real (Metric.closedBall (0 : Space3) R) *
    (Fintype.card Component : ℝ))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := (1+R^2)*(B*K) + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro y hy M hM hL b
  obtain ⟨hv,he,hR⟩ := Z.localize_apply b hy
  let v := trialLocalizedWave g θ θ' b y
  have hPoint (p : Space3) (i : Component) : ‖v p i‖ ≤ K * M := by
    have hFactor (d : Component) : ‖(θ' p : ℂ) * TensorTests.screenCoordinate d p i‖ ≤ 6 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ' p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ' p).2).trans
        (trial_screenCoordinate_norm_le d i p)
    have hKernel (d : Component) :
        ‖∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * y k d)‖ ≤ W * M := by
      calc
        _ ≤ ∫ k, W * ‖weightAmp θ y k d‖ := by
          apply norm_integral_le_of_norm_le ((hL d).1.const_mul W)
          refine .of_forall fun k => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (trialWindowKernel_norm_le g b p k) (norm_nonneg _)
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hL d).2 hW
    unfold v trialLocalizedWave
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Component, 6 * (W * M) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hFactor d) (hKernel d) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; unfold K; ring
  have hWeak : normAmp v ≤ B*K*M := by
    rw [mul_assoc]
    exact bounded_component (amplitude_norm_of_X hv).1 hR (mul_nonneg hK hM) hPoint
  have hScale : (1+R^2)*(B*K) ≤ C := le_add_of_nonneg_right zero_le_one
  rw [← he,weakNorm_physical hv]
  refine ⟨hWeak.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hScale) hM),?_⟩
  · exact le_mul_of_one_le_left (mul_nonneg hB hK) (le_add_of_nonneg_right (sq_nonneg _))
  · have hSupport : ∀ᵐ k ∂volume, R < ‖k‖ → v k = 0 :=
      hR.mono fun k hk hlt => hk (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hlt)
    refine (coordinates_norm_le_xNorm hv).trans ((high_cone_weight hv hSupport).trans ?_)
    calc
      _ ≤ (1+R^2)*(B*K*M) := mul_le_mul_of_nonneg_left hWeak (by positivity)
      _ = (1+R^2)*(B*K)*M := by ring
      _ ≤ C*M := mul_le_mul_of_nonneg_right hScale hM

end QG.Scalar.Fields
