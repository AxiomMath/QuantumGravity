import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalFourier

/-! Identification of the installed localizer with its screened Cartesian
Fourier factorization. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Boson.TensorTests (screenCoordinate screenCoordinate_pair)
open QG.Scalar.Records (rotorSpatialInverse)
open QG.Scalar.Fields (waveL2Multiplier_ae)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private phaseVectorL2_ae phaseVectorIso from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private freeSpace_screen from QG.Scalar.Geometry.Dirichlet.PhaseRiesz
open private pack phaseRealMul phaseRealMul_adjoint phaseRealMul_ae from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private taperedPosition_adjoint from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinScreenedMultiplier
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private waveCoord waveCoord_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalFourier

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev E := ↥freeSpace

private theorem taper_abs {θ : Space3 → ℝ} (hθ : ∀ k, θ k ∈ Icc 0 1) (k : Space3) :
    |θ k| ≤ 1 := (abs_of_nonneg (hθ k).1).trans_le (hθ k).2

private theorem weakHilbert_coordinates {y : Amp} (hy : X 2 y) (i : Component) :
    ⇑((weakHilbert (trialStrongPoint hy)).ofLp i) =ᵐ[volume] fun k => y k i := by
  change ⇑(trialDeweightCoordinates (coordinates 2 y) i) =ᵐ[volume] _
  rw [trialDeweightCoordinates_physical hy]
  exact (coordinates_ae (trialAmplitude_x_zero (amplitude_norm_of_X hy).1) i).mono fun k hk => by
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using hk

private theorem localInput_integrable {θ : Space3 → ℝ} (hθ : Measurable θ)
    (hθ₁ : ∀ k, θ k ∈ Icc 0 1) {R : ℝ}
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) (p : HilbertPhase) (i : Component) :
    Integrable (fun k => (θ k : ℂ) * p.ofLp i k) := by
  let S := Metric.closedBall (0 : Space3) R
  have : IsFiniteMeasure ((volume : Measure Space3).restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Space3) R).measure_lt_top
  have hp : MemLp (fun k => (θ k : ℂ) * p.ofLp i k) 2 volume :=
    (memLp_congr_ae (waveL2Multiplier_ae _ _ (p.ofLp i))).mp
      (Lp.memLp (trialLocalInputTaper hθ hθ₁ (p.ofLp i)))
  have hInt : IntegrableOn (fun k => (θ k : ℂ) * p.ofLp i k) S :=
    (hp.restrict S).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hRep : S.indicator (fun k => (θ k : ℂ) * p.ofLp i k) =
      fun k => (θ k : ℂ) * p.ofLp i k := by
    funext k
    by_cases hk : k ∈ S
    · exact indicator_of_mem hk _
    · rw [indicator_of_notMem hk _, hθR k hk, Complex.ofReal_zero, zero_mul]
  simpa only [hRep] using hInt.integrable_indicator measurableSet_closedBall

private theorem localizedWave_congr_ae (g θ θ' : Space3 → ℝ) (b : Space3)
    {x y : Amp} (h : ∀ d, (fun k => x k d) =ᵐ[volume] fun k => y k d) (k : Space3)
    (i : Component) : trialLocalizedWave g θ θ' b x k i = trialLocalizedWave g θ θ' b y k i := by
  unfold trialLocalizedWave
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply integral_congr_ae
  filter_upwards [h d] with l hl
  rw [hl]

private theorem fibreScreen_inner (k : Space3) (hk : k ≠ 0) (u z : V)
    (hz : Screen k z.ofLp) :
    ⟪WithLp.toLp 2 (trialScreenProject k u.ofLp), z⟫_ℝ = ⟪u,z⟫_ℝ := by
  have h (v w : V) : ⟪v,w⟫_ℝ = (∑ i : Component, w.ofLp i * conj (v.ofLp i)).re := by
    rw [PiLp.inner_apply]
    simp only [Complex.re_sum]
    rfl
  rw [h, h]
  congr 1
  change (∑ a : Component, z.ofLp a * conj (trialScreenProject k u.ofLp a)) =
    ∑ a : Component, z.ofLp a * conj (u.ofLp a)
  calc
    _ = ∑ a : Component, ∑ d : Component,
        (conj (u.ofLp d) * conj (screenCoordinate d k a)) * z.ofLp a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [trialScreenProject, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ d : Component, conj (u.ofLp d) * ∑ a : Component,
        conj (screenCoordinate d k a) * z.ofLp a := by
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = _ := by
      simp only [screenCoordinate_pair hk hz]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The actual tensor-and-scalar localizer of the trial is the screened
adjoint of the original output taper applied to the windowed input
wave. The projection equality holds on every strong input. -/
theorem trialEinsteinInstalledLocalizer_eq
    {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hg : Measurable (fun y : Space3 => η (A⁻¹ • y)))
    (hG : ∀ y : Space3, |η (A⁻¹ • y)| ≤ 1)
    (hgi : Integrable (fun y : Space3 => η (A⁻¹ • y)))
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) {B : ℝ} (hf : trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b) B)
    (x : E) :
    weakHilbert (L.localize b x) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)).adjoint
        (trialEinsteinCenterMultiply (trialEinsteinPositionBump η A b)
          (trialEinsteinTaperedPosition hθ (taper_abs hθ₁) (weakHilbert x)))) := by
  let g := fun y : Space3 => η (A⁻¹ • y)
  let f := trialEinsteinPositionBump η A b
  let p := weakHilbert x
  let w := trialEinsteinCenterMultiply f (trialEinsteinTaperedPosition hθ (taper_abs hθ₁) p)
  let q := (rotorSpatialInverse V).symm w
  let l := weakHilbert (L.localize b x)
  let v : TrialColumnSpace := fun i => trialLocalScalarWindow hg hG b
    (trialLocalInputTaper hθ hθ₁ (p.ofLp i))
  have hq : ∀ᵐ k ∂volume, ∀ i, v i k = (q k).ofLp i := by
    apply ae_all_iff.mpr
    intro i
    have he : waveCoord i q = v i :=
      trialEinsteinLocalFourier_component hg hG hθ hθ₁ b hf p i
    exact he ▸ waveCoord_ae i q
  have hl : ∀ᵐ k ∂volume, ∀ i,
      l.ofLp i k = (θ' k : ℂ) * trialScreenProject k (q k).ofLp i := by
    obtain ⟨y, hy, hyx⟩ := freeSpace_realize x.property
    have hx : trialStrongPoint hy = x := Subtype.ext hyx
    obtain ⟨hy', hx', _⟩ := L.localize_apply b hy
    have hCoords (i : Component) : ⇑(p.ofLp i) =ᵐ[volume] fun k => y k i := by
      rw [show p = weakHilbert (trialStrongPoint hy) from congrArg weakHilbert hx.symm]
      exact weakHilbert_coordinates hy i
    have hlCoords (i : Component) : ⇑(l.ofLp i) =ᵐ[volume]
        fun k => trialLocalizedWave g θ θ' b y k i := by
      have he : weakHilbert (trialStrongPoint hy') = l :=
        congrArg weakHilbert (hx'.trans (congrArg (L.localize b) hx))
      exact he ▸ weakHilbert_coordinates hy' i
    have hActual := trialLocalHilbert_ae hg hG hθ hθ₁ hθ' hθ'₁ b hgi
      (fun i : Component => p.ofLp i) (localInput_integrable hθ hθ₁ hθR p)
    filter_upwards [ae_all_iff.mpr hlCoords, hActual, trialLocalScreenL2_ae hθ' hθ'₁ v, hq]
      with k hlk hActualk hScreen hk i
    rw [hlk i, ← localizedWave_congr_ae g θ θ' b hCoords, ← hActualk i]
    change trialLocalScreenL2 hθ' hθ'₁ v i k = _
    rw [hScreen i, funext hk]
  change l = hilbertFreeSpace.starProjection ((trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)).adjoint w)
  symm
  apply hilbertFreeSpace.eq_starProjection_of_mem_of_inner_eq_zero (weakHilbert_mem (L.localize b x))
  intro z hz
  rw [inner_sub_left, sub_eq_zero, taperedPosition_adjoint,
    ← phaseRealMul_adjoint hθ' (taper_abs hθ'₁), ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  change ⟪q, pack (phaseRealMul hθ' (taper_abs hθ'₁) z)⟫_ℝ = ⟪l,z⟫_ℝ
  rw [← phaseVectorIso.inner_map_map l z]
  change ⟪q, pack (phaseRealMul hθ' (taper_abs hθ'₁) z)⟫_ℝ = ⟪pack l, pack z⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hzScreen : ∀ᵐ k ∂volume, Screen k (fun i => z.ofLp i k) := freeSpace_screen hz
  have hNonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := by
    apply ae_iff.mpr
    rw [show {k : Space3 | ¬ k ≠ 0} = {0} by ext k; simp]
    exact measure_singleton 0
  filter_upwards [phaseVectorL2_ae (phaseRealMul hθ' (taper_abs hθ'₁) z), phaseVectorL2_ae l,
    phaseVectorL2_ae z, ae_all_iff.mpr (phaseRealMul_ae hθ' (taper_abs hθ'₁) z),
    hl, hzScreen, hNonzero] with k hT hL hZ hθk hlk hzk hk
  have ht : pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k = θ' k • pack z k := by
    ext i
    change (pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k).ofLp i = θ' k • (pack z k).ofLp i
    rw [show pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k = _ from hT, show pack z k = _ from hZ]
    exact hθk i
  have hs : pack l k = θ' k • WithLp.toLp 2 (trialScreenProject k (q k).ofLp) := by
    ext i
    change (pack l k).ofLp i = θ' k • trialScreenProject k (q k).ofLp i
    rw [show pack l k = _ from hL]
    exact hlk i
  have hScreen : Screen k (pack z k).ofLp := by
    rw [show pack z k = _ from hZ]
    exact hzk
  change ⟪q k, pack (phaseRealMul hθ' (taper_abs hθ'₁) z) k⟫_ℝ = ⟪pack l k, pack z k⟫_ℝ
  rw [ht, hs, real_inner_smul_right, real_inner_smul_left, fibreScreen_inner k hk (q k) (pack z k) hScreen]

/-- A fixed compactly supported smooth window gives one common strong
bound for the installed localizer and its adjoint in the weak physical
phase pairing, for all allowed dilations, tapers and cutoff radii. -/
theorem trialEinsteinInstalledLocalizer_strongPullback
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∃ P : TrialEinsteinCenterPullback L,
          ∀ b x, ‖phaseEquiv.symm (L.localize b x).val‖ ≤ 13 * B * ‖phaseEquiv.symm x.val‖ ∧
            ‖phaseEquiv.symm (P.localizeAdjoint b x).val‖ ≤ 13 * B * ‖phaseEquiv.symm x.val‖ := by
  obtain ⟨B, hB, hBump⟩ := trialEinsteinPositionBump_multiplier_uniform hη hηc hη₀
  refine ⟨B, hB, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁
  let g := fun y : Space3 => η (A⁻¹ • y)
  have hm : Measurable (fun y : Space3 => A⁻¹ • y) := by fun_prop
  have hg : Measurable g := hη.continuous.measurable.comp hm
  have hG (y : Space3) : |g y| ≤ 1 := hη₀ _
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hgi : Integrable g :=
    (hη.continuous.integrable_of_hasCompactSupport hηc).comp_smul (inv_ne_zero hAp.ne')
  have hK (b : Space3) (x : E) := trialEinsteinInstalledLocalizer_eq L hg hG hgi
    hθ hθ₁ hθR hθ' hθ'₁ b (hBump A hA b) x
  obtain ⟨P, hAdj⟩ := trialEinsteinCenterPullback_of_TaperedPosition_atBound L (hBump A hA)
    hθ (taper_abs hθ₁) hθR hθ' (taper_abs hθ'₁) hK
  refine ⟨P, fun b x => ⟨?_, hAdj b x⟩⟩
  obtain ⟨y, hy, hNorm⟩ := trialEinsteinScreenedPositionMultiply
    (hBump A hA b) hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁) x
  have he : y = L.localize b x := weakHilbert_injective (hy.trans (hK b x).symm)
  exact he ▸ hNorm

end QG.Scalar.Scattering
