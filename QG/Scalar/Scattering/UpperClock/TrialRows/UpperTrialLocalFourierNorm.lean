import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave
import QG.Scalar.Fields.Peierls.WaitAngularInverse
import QG.Scalar.Fields.Reconstruction.WaveFourierCut
import QG.Scalar.BlackHoles.Records.Outgoing.RotorSpatialFourier

/-! Exact Hilbert contraction of the translated spatial window before
the second frequency taper and the spin screen. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (WaveFourierL2 waveL2Multiplier waveL2Multiplier_ae waveL2Multiplier_norm)
open QG.Scalar.Records (rotorSpatialInverse rotorSpatialInverse_ae)
open private angularScaleLp angularScaleLp_ae angularScaleLp_norm angularRep angularRep_qmp
  angularUnit angularUnit_pos angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel
open private complexAngularForward from QG.Scalar.Fields.Peierls.WaitAngularInverse
open private fourier_ae_eq_Lp_of_integrable from QG.Scalar.Fields.Peierls.WaitMomentumRemainder
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay measurable_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

private theorem trialFourierScale_radian :
    trialFourierScale = (Real.sqrt ((2 * Real.pi)^3))⁻¹ := by
  unfold trialFourierScale
  rw [show (-(3 : ℝ)/2) = -(↑(3 : ℕ) * (1/2 : ℝ)) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi),
    Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi), Real.rpow_natCast, ← Real.sqrt_eq_rpow]

private theorem trialAngularForward_ae {f : Space3 → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) :
    ⇑(complexAngularForward (h₂.toLp f)) =ᵐ[volume] fun k =>
      (trialFourierScale : ℂ) * ∫ x : Space3, cis (-⟪x,k⟫_ℝ) * f x := by
  change ⇑(angularScaleLp (𝓕 (h₂.toLp f))) =ᵐ[volume] _
  apply (angularScaleLp_ae _).trans
  filter_upwards [angularRep_qmp.ae (fourier_ae_eq_Lp_of_integrable h₁ h₂).symm] with k hk
  unfold angularRep
  rw [hk, Real.fourier_eq']
  rw [show angularFactor = trialFourierScale by rfl, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have he : -2 * Real.pi * ⟪x, angularUnit⁻¹ • k⟫_ℝ = -⟪x,k⟫_ℝ := by
      rw [real_inner_smul_right, show -2 * Real.pi = -angularUnit by unfold angularUnit; ring,
        ← mul_assoc, neg_mul, mul_inv_cancel₀ angularUnit_pos.ne', neg_one_mul]
    dsimp only
    rw [he]
    simp [cis, smul_eq_mul, mul_comm Complex.I]

variable {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1) (b : Space3)

local notation "U" => rotorSpatialInverse ℂ
private def trialLocalScalarMultiplier := waveL2Multiplier
  (Complex.continuous_ofReal.measurable.comp (hg.comp (measurable_id.sub_const b)))
  (fun y => (Complex.norm_real (g (y-b))).trans_le (hG (y-b)))

local notation "W" => trialLocalScalarMultiplier hg hG b

/-- Apply the actual translated multiplication between the two radian
Fourier isometries. -/
def trialLocalScalarWindow (v : WaveFourierL2) : WaveFourierL2 :=
  complexAngularForward (W (U v))

theorem trialLocalScalarWindow_norm (v : WaveFourierL2) :
    ‖trialLocalScalarWindow hg hG b v‖ ≤ ‖v‖ := by
  change ‖angularScaleLp ((Lp.fourierTransformₗᵢ Space3 ℂ) (W (U v)))‖ ≤ ‖v‖
  rw [angularScaleLp_norm, LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm W (U v)).trans (by
    rw [LinearIsometryEquiv.norm_map]
    have hW : ‖W‖ ≤ 1 := waveL2Multiplier_norm _ _
    exact (mul_le_mul_of_nonneg_right hW (norm_nonneg v)).trans_eq (one_mul _))

/-- The operator agrees on integrable L² columns with the actual
Cartesian conserving kernel and its fixed unitary normalization. -/
theorem trialLocalScalarWindow_ae {f : Space3 → ℂ} (hf : Integrable f)
    (hfm : Measurable f) (hf₂ : MemLp f 2 volume) (hgi : Integrable g) :
    ⇑(trialLocalScalarWindow hg hG b (hf₂.toLp f)) =ᵐ[volume] fun p =>
      ∫ k, trialWindowKernel g b p k * f k := by
  let a (y : Space3) := ∫ k : Space3, cis ⟪y,k⟫_ℝ * f k
  let v := W (U (hf₂.toLp f))
  let z (y : Space3) := (g (y-b) : ℂ) * ((trialFourierScale : ℂ) * a y)
  have hz : v =ᵐ[volume] z := by
    filter_upwards [waveL2Multiplier_ae
      (Complex.continuous_ofReal.measurable.comp (hg.comp (measurable_id.sub_const b)))
      (fun y => (Complex.norm_real (g (y-b))).trans_le (hG (y-b))) (U (hf₂.toLp f)),
      rotorSpatialInverse_ae hf hf₂] with y hy hui
    change v y = _ at hy
    rw [hy,hui, ← trialFourierScale_radian, Complex.real_smul]
    simp only [z, a, smul_eq_mul, real_inner_comm, Function.comp_apply, id_eq]
  have hz₂ : MemLp z 2 volume := (memLp_congr_ae hz).mp (Lp.memLp v)
  have ha : Measurable a :=
    ((measurable_cis_delay (by fun_prop : Measurable (fun p : Space3 × Space3 => ⟪p.1,p.2⟫_ℝ))).mul
      (hfm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hgL : Integrable (fun y => g (y-b)) := by
    simpa [sub_eq_add_neg] using hgi.comp_add_right (-b)
  have hz₁ : Integrable z := by
    apply (hgL.norm.mul_const (trialFourierScale * (∫ k, ‖f k‖))).mono'
      (Measurable.aestronglyMeasurable ((Complex.continuous_ofReal.measurable.comp
        (hg.comp (measurable_id.sub_const b))).mul (measurable_const.mul ha)))
    apply Eventually.of_forall
    intro y
    have hscale : 0 ≤ trialFourierScale := by unfold trialFourierScale; positivity
    change ‖z y‖ ≤ _
    rw [show ‖z y‖ = ‖g (y-b)‖ * (trialFourierScale * ‖a y‖) by
      simp [z, Complex.norm_real, abs_of_nonneg hscale]]
    gcongr
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul, norm_cis_delay, one_mul])
  have he : v = hz₂.toLp z := Lp.ext (hz.trans hz₂.coeFn_toLp.symm)
  change ⇑(complexAngularForward v) =ᵐ[volume] _
  rw [he]
  apply (trialAngularForward_ae hz₁ hz₂).trans
  apply Eventually.of_forall
  intro p
  dsimp only
  rw [← trialWindowKernel_integral hg hfm hgi hf b p]
  simp only [z, a]
  rw [show (fun y : Space3 => cis (-⟪y,p⟫_ℝ) *
      ((g (y-b) : ℂ) * ((trialFourierScale : ℂ) * ∫ k, cis ⟪y,k⟫_ℝ * f k))) =
      (fun y => (trialFourierScale : ℂ) *
        ((g (y-b) : ℂ) * cis (-⟪y,p⟫_ℝ) * ∫ k, cis ⟪y,k⟫_ℝ * f k)) by
    funext y
    ring, integral_const_mul, pow_two, mul_assoc]

end QG.Scalar.Scattering
