import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The tapered map to physical position is a contraction for Cartesian
volume, with the original radian Fourier normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private taperedVector from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Position := Lp V 2 (volume : Measure Space3)

private def phaseVector (p : HilbertPhase) (k : Space3) : V :=
  WithLp.toLp 2 (fun i => p.ofLp i k)

private theorem phaseVector_memLp (p : HilbertPhase) : MemLp (phaseVector p) 2 volume :=
  MemLp.of_eval_piLp fun i => Lp.memLp (p.ofLp i)

private theorem norm_sq_L2 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Lp F 2 (volume : Measure Space3)) :
    ‖p‖ ^ 2 = ∫ k, ‖p k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private def phaseVectorL2 (p : HilbertPhase) : Position := (phaseVector_memLp p).toLp _

private theorem phaseVectorL2_ae (p : HilbertPhase) :
    ⇑(phaseVectorL2 p) =ᵐ[volume] phaseVector p := (phaseVector_memLp p).coeFn_toLp

private theorem phaseVectorL2_norm (p : HilbertPhase) : ‖phaseVectorL2 p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_L2,
    PiLp.norm_sq_eq_of_L2 (fun _ : Component => Lp ℂ 2 (volume : Measure Space3))]
  simp_rw [norm_sq_L2 (p.ofLp _)]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (p.ofLp i)).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [phaseVectorL2_ae p] with k hk
  rw [hk, PiLp.norm_sq_eq_of_L2 (fun _ : Component => ℂ)]
  rfl

private def phaseVectorIso : HilbertPhase →ₗᵢ[ℝ] Position where
  toFun := phaseVectorL2
  map_add' p q := by
    apply Lp.ext
    filter_upwards [phaseVectorL2_ae (p + q), phaseVectorL2_ae p, phaseVectorL2_ae q,
      Lp.coeFn_add (phaseVectorL2 p) (phaseVectorL2 q),
      ae_all_iff.mpr (fun i : Component => Lp.coeFn_add (p.ofLp i) (q.ofLp i))]
      with k hpq hp hq hadd hcoord
    rw [hpq, hadd, Pi.add_apply, hp, hq]
    ext i
    exact hcoord i
  map_smul' r p := by
    apply Lp.ext
    filter_upwards [phaseVectorL2_ae (r • p), phaseVectorL2_ae p,
      Lp.coeFn_smul r (phaseVectorL2 p),
      ae_all_iff.mpr (fun i : Component => Lp.coeFn_smul r (p.ofLp i))]
      with k hrp hp hsmul hcoord
    rw [hrp, RingHom.id_apply, hsmul, Pi.smul_apply, hp]
    ext i
    exact hcoord i
  norm_map' := phaseVectorL2_norm

variable {θ : Space3 → ℝ}

private theorem complexTaper_measurable (hθ : Measurable θ) :
    Measurable (fun k => (θ k : ℂ)) := Complex.continuous_ofReal.measurable.comp hθ

private theorem complexTaper_bound (hθ₁ : ∀ k, |θ k| ≤ 1) :
    ∀ k, ‖(θ k : ℂ)‖ ≤ 1 := fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hθ₁ k

private def taperedPhase (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) :
    HilbertPhase →L[ℝ] HilbertPhase :=
  phaseEquiv.symm.toContinuousLinearMap ∘L
    mulPhase (complexTaper_measurable hθ) (complexTaper_bound hθ₁) ∘L phaseEquiv.toContinuousLinearMap

private theorem taperedPhase_ae (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (p : HilbertPhase) (i : Component) :
    ⇑((taperedPhase hθ hθ₁ p).ofLp i) =ᵐ[volume] fun k => (θ k : ℂ) * p.ofLp i k :=
  mulPhase_ae (complexTaper_measurable hθ) (complexTaper_bound hθ₁) (phaseEquiv p) i

private theorem taperedPhase_norm (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (p : HilbertPhase) : ‖taperedPhase hθ hθ₁ p‖ ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [taperedPhase_ae hθ hθ₁ p i] with k hk
  rw [hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (complexTaper_bound hθ₁ k) (norm_nonneg _)

private def taperedFourierMap (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) :
    HilbertPhase →L[ℝ] Position :=
  phaseVectorIso.toContinuousLinearMap ∘L taperedPhase hθ hθ₁

/-- The original tapered inverse Fourier transform in the weak physical
Hilbert norm. -/
def trialEinsteinTaperedPosition (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) :
    HilbertPhase →L[ℝ] Position :=
  trialEinsteinCenterPositionMap (taperedFourierMap hθ hθ₁)

theorem trialEinsteinTaperedPosition_norm (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) :
    ‖trialEinsteinTaperedPosition hθ hθ₁‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖rotorSpatialInverse V (phaseVectorIso (taperedPhase hθ hθ₁ p))‖ ≤ 1 * ‖p‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, one_mul]
  exact taperedPhase_norm hθ hθ₁ p

private theorem taperedFourierMap_ae (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    {y : Amp} (hy : X 2 y) :
    ⇑(taperedFourierMap hθ hθ₁ (weakHilbert (trialStrongPoint hy))) =ᵐ[volume] taperedVector θ y := by
  have h0 := trialAmplitude_x_zero (amplitude_norm_of_X hy).1
  have hcoords : ∀ i : Component, ⇑((weakHilbert (trialStrongPoint hy)).ofLp i) =ᵐ[volume] fun k => y k i := by
    intro i
    change ⇑(trialDeweightCoordinates (coordinates 2 y) i) =ᵐ[volume] _
    rw [trialDeweightCoordinates_physical hy]
    exact (coordinates_ae h0 i).mono fun k hk => by
      simpa only [xWeight, weightedAmp, pow_zero, one_smul] using hk
  let p := weakHilbert (trialStrongPoint hy)
  filter_upwards [phaseVectorL2_ae (taperedPhase hθ hθ₁ p), ae_all_iff.mpr (taperedPhase_ae hθ hθ₁ p),
    ae_all_iff.mpr hcoords] with k hp hm hyk
  change phaseVectorL2 (taperedPhase hθ hθ₁ p) k = _
  rw [hp]
  ext i
  change (taperedPhase hθ hθ₁ p).ofLp i k = (θ k : ℂ) * y k i
  rw [hm i, hyk i]

theorem trialEinsteinTaperedPosition_ae {η θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) (z : ↥freeSpace) :
    ⇑(trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert z)) =ᵐ[volume] fun b => L.wave b z := by
  apply trialEinsteinCenterPositionMap_ae L (taperedFourierMap hθ hθ₁) (taperedFourierMap_ae hθ hθ₁) _ z
  intro y hy
  let B := Metric.closedBall (0 : Space3) R
  have : IsFiniteMeasure ((volume : Measure Space3).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : Space3) R).measure_lt_top
  have hLp : MemLp (taperedVector θ y) 2 volume :=
    (memLp_congr_ae (taperedFourierMap_ae hθ hθ₁ hy)).mp (Lp.memLp _)
  have hIn : IntegrableOn (taperedVector θ y) B :=
    (hLp.restrict B).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hRepr : B.indicator (taperedVector θ y) = taperedVector θ y := by
    funext k
    by_cases hk : k ∈ B
    · exact Set.indicator_of_mem hk _
    · rw [Set.indicator_of_notMem hk]
      ext i
      simp [taperedVector, hθR k hk]
  simpa only [hRepr] using hIn.integrable_indicator measurableSet_closedBall

/-- The original two wave factors contract with constant one, independent
of the radius, the second taper and the translated window. -/
theorem trialEinsteinTaperedPosition_pair {η θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) (v w : ↥freeSpace) :
    Integrable (fun b => ‖L.wave b v‖ * ‖L.wave b w‖) ∧
      (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤ weakNorm v * weakNorm w := by
  simpa only [one_pow, one_mul] using
    trialEinsteinCenterWave_pair_of_L2 L (trialEinsteinTaperedPosition hθ hθ₁)
      (trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR) (trialEinsteinTaperedPosition_norm hθ hθ₁) v w

end QG.Scalar.Scattering
