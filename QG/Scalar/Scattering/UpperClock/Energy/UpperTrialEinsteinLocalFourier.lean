import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert

/-! Coordinate compatibility of the vector radian Fourier operator and
the scalar Fourier factors in the physical localizer. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse rotorSpatialInverse_ae)
open QG.Scalar.Fields (waveL2Multiplier_ae)
open private dilationIso dilationIso_ae dilationRep dilationFactor radianUnit_pos
  from QG.Scalar.BlackHoles.Records.Outgoing.RotorSpatialFourier
open private angularScaleLp angularScaleLp_ae angularRep angularFactor angularUnit
  from QG.Scalar.Geometry.Dirichlet.Plancherel
open private complexAngularInverse complexAngularForward complexAngularForward_inverse
  from QG.Scalar.Fields.Peierls.WaitAngularInverse
open private phaseVectorL2_ae phaseVectorIso
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private pack phaseRealMul phaseRealMul_ae centerMultiply_eq_vectorRealMul vectorRealMul_ae
  complexWeight_measurable complexWeight_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private trialLocalScalarMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)
private abbrev ScalarWave := Lp ℂ 2 (volume : Measure Space3)

private abbrev scalarCoord (i : Component) := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Component => ℂ) i

private def waveCoord (i : Component) : Wave →L[ℂ] ScalarWave :=
  (scalarCoord i).compLpL 2 volume

private theorem waveCoord_ae (i : Component) (p : Wave) :
    ⇑(waveCoord i p) =ᵐ[volume] fun k => (p k).ofLp i :=
  (scalarCoord i).coeFn_compLpL p

private theorem scalarRadianInverse (p : ScalarWave) :
    complexAngularInverse p = rotorSpatialInverse ℂ p := by
  apply Lp.ext
  change ⇑(angularScaleLp (𝓕⁻ p)) =ᵐ[volume] ⇑(dilationIso radianUnit_pos (𝓕⁻ p))
  exact (angularScaleLp_ae _).trans (dilationIso_ae radianUnit_pos _).symm

private theorem scalarRadianForward (p : ScalarWave) :
    complexAngularForward p = (rotorSpatialInverse ℂ).symm p := by
  conv_lhs => rw [← (rotorSpatialInverse ℂ).apply_symm_apply p, ← scalarRadianInverse]
  exact complexAngularForward_inverse _

private theorem waveCoord_inverse (i : Component) (p : Wave) :
    waveCoord i (rotorSpatialInverse V p) = rotorSpatialInverse ℂ (waveCoord i p) := by
  let U := rotorSpatialInverse V
  let U₀ := rotorSpatialInverse ℂ
  let C := {p : Wave | waveCoord i (U p) = U₀ (waveCoord i p)}
  have hc : IsClosed C :=
    isClosed_eq ((waveCoord i).continuous.comp U.continuous)
      (U₀.continuous.comp (waveCoord i).continuous)
  apply hc.closure_subset_iff.mpr ?_ ((Lp.simpleFunc.dense (E := V) (μ := (volume : Measure Space3))
    (p := 2) (by norm_num)) p)
  intro q hq
  let q₀ : Lp.simpleFunc V 2 (volume : Measure Space3) := ⟨q, hq⟩
  have hi : Integrable q :=
    ((SimpleFunc.memLp_iff_integrable (p := 2) (by norm_num) (by norm_num)).mp
      (Lp.simpleFunc.memLp q₀)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun q₀)
  have hi₀ : Integrable (waveCoord i q) :=
    ((scalarCoord i).integrable_comp hi).congr (waveCoord_ae i q).symm
  have hU : ⇑(U q) =ᵐ[volume] fun y =>
      (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ • ∫ k : Space3, cis ⟪k,y⟫_ℝ • q k := by
    simpa only [U, Lp.toLp_coeFn] using rotorSpatialInverse_ae hi (Lp.memLp q)
  have hU₀ : ⇑(U₀ (waveCoord i q)) =ᵐ[volume] fun y =>
      (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ • ∫ k : Space3, cis ⟪k,y⟫_ℝ • waveCoord i q k := by
    simpa only [U₀, Lp.toLp_coeFn] using rotorSpatialInverse_ae hi₀ (Lp.memLp (waveCoord i q))
  change waveCoord i (U q) = U₀ (waveCoord i q)
  apply Lp.ext
  filter_upwards [waveCoord_ae i (U q), hU, hU₀] with y h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  let P := (scalarCoord i).restrictScalars ℝ
  change P ((Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ •
    ∫ k : Space3, cis ⟪k,y⟫_ℝ • q k) = _
  have hc : Continuous (fun k : Space3 => cis ⟪k,y⟫_ℝ) := by unfold cis; fun_prop
  have hInt : Integrable (fun k : Space3 => cis ⟪k,y⟫_ℝ • q k) :=
    hi.norm.mono' (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable)
      (Eventually.of_forall fun k => by rw [norm_smul, norm_cis_delay, one_mul])
  rw [P.map_smul, ← P.integral_comp_comm hInt]
  congr 1
  apply integral_congr_ae
  filter_upwards [waveCoord_ae i q] with k hk
  change scalarCoord i (cis ⟪k,y⟫_ℝ • q k) = _
  rw [map_smul, hk]
  rfl

private theorem waveCoord_forward (i : Component) (p : Wave) :
    waveCoord i ((rotorSpatialInverse V).symm p) = (rotorSpatialInverse ℂ).symm (waveCoord i p) := by
  apply (rotorSpatialInverse ℂ).injective
  rw [← waveCoord_inverse, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem waveCoord_pack (i : Component) (p : HilbertPhase) :
    waveCoord i (pack p) = p.ofLp i := by
  apply Lp.ext
  filter_upwards [waveCoord_ae i (pack p), phaseVectorL2_ae p] with k hc hp
  change pack p k = _ at hp
  rw [hc, hp]
  rfl

private theorem waveCoord_positionMultiply {g : Space3 → ℝ} (hg : Measurable g)
    (hG : ∀ y, |g y| ≤ 1) (b : Space3)
    {B : ℝ} (hf : trialEinsteinMultiplierBound (fun y => g (y-b)) B)
    (p : Wave) (i : Component) :
    waveCoord i (trialEinsteinCenterMultiply (fun y => g (y-b)) p) =
      trialLocalScalarMultiplier hg hG b (waveCoord i p) := by
  apply Lp.ext
  rw [centerMultiply_eq_vectorRealMul hf]
  filter_upwards [waveCoord_ae i _, waveCoord_ae i p, vectorRealMul_ae hf.1.continuous.measurable
    (fun y => (hf.2.2 y).1) p, waveL2Multiplier_ae _ _ (waveCoord i p)] with k h₁ h₂ hv hw
  change trialLocalScalarMultiplier hg hG b (waveCoord i p) k =
    (g (k-b) : ℂ) * waveCoord i p k at hw
  rw [h₁, hw, h₂, hv]
  rfl

private theorem phaseRealMul_localInput {θ : Space3 → ℝ} (hθ : Measurable θ)
    (hθ₁ : ∀ k, θ k ∈ Set.Icc 0 1) (p : HilbertPhase) (i : Component) :
    (phaseRealMul hθ (fun k => (abs_of_nonneg (hθ₁ k).1).trans_le (hθ₁ k).2) p).ofLp i =
      trialLocalInputTaper hθ hθ₁ (p.ofLp i) := by
  apply Lp.ext
  exact (phaseRealMul_ae hθ _ p i).trans (waveL2Multiplier_ae _ _ (p.ofLp i)).symm

/-- Each component of the vector-valued, windowed Cartesian Fourier
operator is the production scalar Fourier factor on the same component. -/
theorem trialEinsteinLocalFourier_component {g θ : Space3 → ℝ} (hg : Measurable g)
    (hG : ∀ y, |g y| ≤ 1) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Set.Icc 0 1)
    (b : Space3) {B : ℝ} (hf : trialEinsteinMultiplierBound (fun y => g (y-b)) B)
    (p : HilbertPhase) (i : Component) :
    waveCoord i ((rotorSpatialInverse V).symm
      (trialEinsteinCenterMultiply (fun y => g (y-b)) (trialEinsteinTaperedPosition hθ
        (fun k => (abs_of_nonneg (hθ₁ k).1).trans_le (hθ₁ k).2) p))) =
      trialLocalScalarWindow hg hG b (trialLocalInputTaper hθ hθ₁ (p.ofLp i)) := by
  rw [waveCoord_forward, waveCoord_positionMultiply hg hG b hf, ← scalarRadianForward]
  change complexAngularForward (trialLocalScalarMultiplier hg hG b
    (waveCoord i (rotorSpatialInverse V (pack (phaseRealMul hθ (fun k => (abs_of_nonneg (hθ₁ k).1).trans_le (hθ₁ k).2) p))))) = _
  rw [waveCoord_inverse, waveCoord_pack, phaseRealMul_localInput hθ hθ₁]
  rfl

end QG.Scalar.Scattering
