import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Phase derivatives of the center integral with the original inverse
Fourier evaluation, tapers, and translated position window. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace
private abbrev V := PiLp 2 (fun _ : Component => ℂ)
local notation "Dual" => (E →L[ℝ] ℝ)
private local instance : NormedAddCommGroup Dual := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Dual := ContinuousLinearMap.toNormedSpace

/-- The phase chart realizations agree with the inverse Fourier evaluation
and the actual screened convolution for the scaled position window. -/
structure TrialEinsteinCenterOperators (η θ θ' : Space3 → ℝ) (A R : ℝ) where
  wave : Space3 → E →L[ℝ] V
  localize : Space3 → E →L[ℝ] E
  wave_apply : ∀ b {y : Amp} (hy : X 2 y) d,
    (wave b (trialStrongPoint hy)).ofLp d =
      (trialFourierScale : ℂ) * ∫ k, cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * y k d)
  localize_apply : ∀ b {y : Amp} (hy : X 2 y),
    ∃ hl : X 2 (trialLocalizedWave (fun s => η (A⁻¹ • s)) θ θ' b y),
      trialStrongPoint hl = localize b (trialStrongPoint hy) ∧
      ∀ᵐ k ∂volume, k ∉ Metric.closedBall (0 : Space3) R →
        trialLocalizedWave (fun s => η (A⁻¹ • s)) θ θ' b y k = 0

section CenterJets

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}

private def centerPair (U : E →L[ℝ] V) : E →L[ℝ] Dual :=
  (2 : ℝ) • (innerSL ℝ (E := V)).bilinearComp U U

private theorem centerPair_apply (U : E →L[ℝ] V) (x v : E) :
    centerPair U x v = 2 * ⟪U x, U v⟫_ℝ := rfl

private def intensity (U : E →L[ℝ] V) (x : E) : ℝ := ‖U x‖ ^ 2

private theorem intensity_hasFDerivAt (U : E →L[ℝ] V) (x : E) :
    HasFDerivAt (intensity U) (centerPair U x) x := by
  have he : intensity U = fun z => (2 : ℝ)⁻¹ * centerPair U z (id z) := by
    funext z
    rw [intensity, centerPair_apply, id_eq, real_inner_self_eq_norm_sq]
    ring
  have h := ((centerPair U).hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_mul ((2 : ℝ)⁻¹)
  have hmap : (2 : ℝ)⁻¹ • (centerPair U x ∘L ContinuousLinearMap.id ℝ E +
      (centerPair U).flip (id x)) = centerPair U x := by
    ext v : 1
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, id_eq, centerPair_apply]
    rw [real_inner_comm (U v) (U x)]
    ring
  rw [he]
  simpa only [hmap] using h

private def localDensity (c : Constants) (N : ℕ) (β : ℝ) (K : E →L[ℝ] E) (x : E) : ℝ :=
  trialEinsteinDensity c N β (K x)

private def localDensityDeriv (c : Constants) (N : ℕ) (β : ℝ) (K : E →L[ℝ] E) (x : E) : Dual :=
  (trialWeakPhasePair (trialEinsteinDensityGradient c N β (K x))).comp K

private def localDensityHessian (c : Constants) (N : ℕ) (β : ℝ)
    (K : E →L[ℝ] E) (x : E) : E →L[ℝ] Dual :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip K).comp
    (((trialWeakPhasePair : E →L[ℝ] Dual).comp
      (trialEinsteinDensityGradientDerivative c N β (K x))).comp K)

private theorem localDensity_hasFDerivAt (c : Constants) (N : ℕ) (β : ℝ) (K : E →L[ℝ] E) (x : E) :
    HasFDerivAt (localDensity c N β K) (localDensityDeriv c N β K x) x :=
  (trialEinsteinDensity_hasFDerivAt c N β (K x)).comp x K.hasFDerivAt

private theorem localDensityDeriv_hasFDerivAt (c : Constants) (N : ℕ) (β : ℝ) (K : E →L[ℝ] E) (x : E) :
    HasFDerivAt (localDensityDeriv c N β K) (localDensityHessian c N β K x) x := by
  let L := (ContinuousLinearMap.compL ℝ E E ℝ).flip K
  have he : localDensityDeriv c N β K =
      (L : Dual → Dual) ∘ fderiv ℝ (trialEinsteinDensity c N β) ∘ K := by
    funext z
    exact congrArg (fun d : Dual => d.comp K) (trialEinsteinDensity_hasFDerivAt c N β (K z)).fderiv.symm
  rw [he]
  have hF : HasFDerivAt (fderiv ℝ (trialEinsteinDensity c N β) ∘ K)
      ((trialWeakPhasePair.comp (trialEinsteinDensityGradientDerivative c N β (K x))).comp K) x :=
    HasFDerivAt.comp (G := Dual) x (trialEinsteinDensity_fderiv_hasFDerivAt c N β (K x)) K.hasFDerivAt
  exact HasFDerivAt.comp (G := Dual) (g := L) (g' := L) x L.hasFDerivAt hF

private theorem localDensityHessian_apply (c : Constants) (N : ℕ) (β : ℝ)
    (K : E →L[ℝ] E) (x v w : E) :
    localDensityHessian c N β K x v w =
      fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β)) (K x) (K v) (K w) := by
  rw [(trialEinsteinDensity_fderiv_hasFDerivAt c N β (K x)).fderiv]
  rfl

variable (L : TrialEinsteinCenterOperators η θ θ' A R) (c : Constants) (N : ℕ) (β : ℝ)

def trialEinsteinCenterIntegrand (x : E) (b : Space3) : ℝ :=
  intensity (L.wave b) x * localDensity c N β (L.localize b) x

def trialEinsteinCenterDeriv (x : E) (b : Space3) : Dual :=
  intensity (L.wave b) x • localDensityDeriv c N β (L.localize b) x +
    localDensity c N β (L.localize b) x • centerPair (L.wave b) x

def trialEinsteinCenterHessian (x : E) (b : Space3) : E →L[ℝ] Dual :=
  (intensity (L.wave b) x • localDensityHessian c N β (L.localize b) x +
    (centerPair (L.wave b) x).smulRight (localDensityDeriv c N β (L.localize b) x)) +
  (localDensity c N β (L.localize b) x • centerPair (L.wave b) +
    (localDensityDeriv c N β (L.localize b) x).smulRight (centerPair (L.wave b) x))

theorem trialEinsteinCenterIntegrand_hasFDerivAt (x : E) (b : Space3) :
    HasFDerivAt (fun z => trialEinsteinCenterIntegrand L c N β z b)
      (trialEinsteinCenterDeriv L c N β x b) x :=
  (intensity_hasFDerivAt (L.wave b) x).mul (localDensity_hasFDerivAt c N β (L.localize b) x)

theorem trialEinsteinCenterDeriv_hasFDerivAt (x : E) (b : Space3) :
    HasFDerivAt (fun z => trialEinsteinCenterDeriv L c N β z b)
      (trialEinsteinCenterHessian L c N β x b) x :=
  ((intensity_hasFDerivAt (L.wave b) x).smul
    (localDensityDeriv_hasFDerivAt c N β (L.localize b) x)).add
      ((localDensity_hasFDerivAt c N β (L.localize b) x).smul (centerPair (L.wave b)).hasFDerivAt)

theorem trialEinsteinCenterHessian_apply (x v w : E) (b : Space3) :
    trialEinsteinCenterHessian L c N β x b v w =
      intensity (L.wave b) x *
        fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β))
          (L.localize b x) (L.localize b v) (L.localize b w) +
      centerPair (L.wave b) x v * localDensityDeriv c N β (L.localize b) x w +
      localDensity c N β (L.localize b) x * centerPair (L.wave b) v w +
      localDensityDeriv c N β (L.localize b) x v * centerPair (L.wave b) x w := by
  simp only [trialEinsteinCenterHessian, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, localDensityHessian_apply]
  ring

def trialEinsteinCenterMass (x : E) : ℝ :=
  ∫ b, trialEinsteinCenterIntegrand L c N β x b

/-- The actual biased list of degree j^4, evaluated at the translated
position localization. The intensity sums over the original components. -/
theorem trialEinsteinCenterMass_physical (a : ℝ) (j N : ℕ) (hN : N + 2 = j ^ 4)
    {y : Amp} (hy : X 2 y) :
    trialEinsteinCenterMass L c N (trialOrderedStageBeta a j) (trialStrongPoint hy) =
      trialEinsteinLocalizedMass c R a j
        (fun b => ∑ d : Component,
          ‖(trialFourierScale : ℂ) * ∫ k, cis ⟪b,k⟫_ℝ * ((θ k : ℂ) * y k d)‖ ^ 2)
        (fun b => trialLocalizedWave (fun s => η (A⁻¹ • s)) θ θ' b y) := by
  apply integral_congr_ae
  filter_upwards [] with b
  obtain ⟨hl, he, hs⟩ := L.localize_apply b hy
  unfold trialEinsteinCenterIntegrand intensity localDensity
  rw [← he, trialEinsteinDensity_physical c N a R j hl hs, hN, PiLp.norm_sq_eq_of_L2]
  simp only [L.wave_apply]

end CenterJets

/-- Integrability and domination for the three actual Bochner integrands.
The center measure is Cartesian volume. The common neighborhood is
independent of the center. -/
structure TrialEinsteinCenterDomination {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (c : Constants) (N : ℕ) (β : ℝ) (x : E) where
  domain : Set E
  neighborhood : domain ∈ 𝓝 x
  value_measurable : ∀ z ∈ domain,
    AEStronglyMeasurable (trialEinsteinCenterIntegrand L c N β z) volume
  value_integrable : ∀ z ∈ domain, Integrable (trialEinsteinCenterIntegrand L c N β z)
  derivative_measurable : ∀ z ∈ domain,
    AEStronglyMeasurable (trialEinsteinCenterDeriv L c N β z) volume
  hessian_measurable : AEStronglyMeasurable (trialEinsteinCenterHessian L c N β x) volume
  derivativeEnvelope : Space3 → ℝ
  hessianEnvelope : Space3 → ℝ
  derivativeEnvelope_integrable : Integrable derivativeEnvelope
  hessianEnvelope_integrable : Integrable hessianEnvelope
  derivative_le : ∀ᵐ b ∂volume, ∀ z ∈ domain,
    ‖trialEinsteinCenterDeriv L c N β z b‖ ≤ derivativeEnvelope b
  hessian_le : ∀ᵐ b ∂volume, ∀ z ∈ domain,
    ‖trialEinsteinCenterHessian L c N β z b‖ ≤ hessianEnvelope b

section IntegralJets

variable {η θ θ' : Space3 → ℝ} {A R : ℝ} {L : TrialEinsteinCenterOperators η θ θ' A R}
variable {c : Constants} {N : ℕ} {β : ℝ} {x : E}
variable (D : TrialEinsteinCenterDomination L c N β x)

include D in
theorem trialEinsteinCenterMass_hasFDerivAt :
    HasFDerivAt (trialEinsteinCenterMass L c N β) (∫ b, trialEinsteinCenterDeriv L c N β x b) x := by
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le D.neighborhood
    (Filter.Eventually.mono D.neighborhood D.value_measurable) (D.value_integrable _ (mem_of_mem_nhds D.neighborhood))
    (D.derivative_measurable _ (mem_of_mem_nhds D.neighborhood)) D.derivative_le
    D.derivativeEnvelope_integrable (Eventually.of_forall fun b z _ =>
      trialEinsteinCenterIntegrand_hasFDerivAt L c N β z b)

include D in
theorem trialEinsteinCenterMass_fderiv_hasFDerivAt :
    HasFDerivAt (fderiv ℝ (trialEinsteinCenterMass L c N β))
      (∫ b, trialEinsteinCenterHessian L c N β x b) x := by
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.mp D.neighborhood
  have hNear : ∀ᶠ z in 𝓝 x, (∫ b, trialEinsteinCenterDeriv L c N β z b) =
      fderiv ℝ (trialEinsteinCenterMass L c N β) z := by
    filter_upwards [hso.mem_nhds hxs] with z hz
    have hzD := hs hz
    have hzN := mem_of_superset (hso.mem_nhds hz) hs
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hzN
      (Filter.Eventually.mono hzN D.value_measurable) (D.value_integrable _ hzD)
      (D.derivative_measurable _ hzD) D.derivative_le D.derivativeEnvelope_integrable
      (Eventually.of_forall fun b u _ => trialEinsteinCenterIntegrand_hasFDerivAt L c N β u b)).fderiv.symm
  have hI : Integrable (trialEinsteinCenterDeriv L c N β x) :=
    D.derivativeEnvelope_integrable.mono' (D.derivative_measurable _ (hs hxs))
      (D.derivative_le.mono fun b hb => hb _ (hs hxs))
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le D.neighborhood
    (Filter.Eventually.mono D.neighborhood D.derivative_measurable) hI D.hessian_measurable
    D.hessian_le D.hessianEnvelope_integrable (Eventually.of_forall fun b z _ =>
      trialEinsteinCenterDeriv_hasFDerivAt L c N β z b)
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.symm hNear)

end IntegralJets

end QG.Scalar.Scattering
