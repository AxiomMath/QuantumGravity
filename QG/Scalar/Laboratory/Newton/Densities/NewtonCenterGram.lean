import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterContinuity
import QG.Scalar.Fields.Newton.Spin.NewtonPositionSlots

/-! The weighted removal Gram as an integral on the strong energy phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Fields Canonical.BH.RegularFlow Geometry.Dirichlet

open private realMultiplier realMultiplier_physical weighted_X pair_weight_move
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private prepend prepend_apply energyPair energyPair_diagonal
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
open private pair_bound prepend_norm coefficient_integrability centerHalfPair_continuous
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private pairAmp_translate_self translate_cis_norm from QG.Scalar.Geometry.Dirichlet.PositionOrbit
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev GramPhase := ↥freeSpace
private abbrev GramPair := GramPhase →L[ℝ] GramPhase →L[ℝ] ℝ
private abbrev GramForm (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => GramPhase) ℝ

private local instance : NormedAddCommGroup (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
  (L : TrialEinsteinCenterOperators η θ θ' A R)
  {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

/-- The same two localized quadratic factors as in the removal Gram,
with the actual inverse-Fourier intensity on the unlocalized pair. -/
def newtonCenterGram (x : GramPhase) : ℝ :=
  ∫ b, ‖L.wave b x‖ ^ 2 * (strongFree (L.localize b x) *
    ((2 : ℝ)⁻¹ * trialWeakPhasePair (realMultiplier hw hwC (L.localize b x)) (L.localize b x)))

private def gramDensity (K : GramPhase →L[ℝ] GramPhase) (P : GramPair) : GramForm 4 :=
  prepend (energyPair.bilinearComp K K)
    (prepend (P.bilinearComp K K) (ContinuousMultilinearMap.uncurry0 ℝ GramPhase (1 : ℝ)))

private theorem gramLocalPair_norm (P : GramPair) (K : GramPhase →L[ℝ] GramPhase) :
    ‖P.bilinearComp K K‖ ≤ ‖P‖ * ‖K‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖P (K u) (K v)‖ ≤ _
  calc
    _ ≤ ‖P‖ * ‖K u‖ * ‖K v‖ := pair_bound _ _ _
    _ ≤ ‖P‖ * (‖K‖ * ‖u‖) * (‖K‖ * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (K.le_opNorm u) (ContinuousLinearMap.opNorm_nonneg P))
        (K.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem gramDensity_norm (P : GramPair) {K : GramPhase →L[ℝ] GramPhase}
    {C : ℝ} (hK : ‖K‖ ≤ C) :
    ‖gramDensity K P‖ ≤ (‖energyPair‖ * C ^ 2) * (‖P‖ * C ^ 2) := by
  have hPair (B : GramPair) : ‖B.bilinearComp K K‖ ≤ ‖B‖ * C ^ 2 :=
    (gramLocalPair_norm B K).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg K) hK 2) (ContinuousLinearMap.opNorm_nonneg B))
  have hOne : ‖ContinuousMultilinearMap.uncurry0 ℝ GramPhase (1 : ℝ)‖ ≤ 1 := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
    intro u
    simp only [ContinuousMultilinearMap.uncurry0_apply, norm_one, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, le_refl]
  have hInner := (prepend_norm _ _).trans
    (mul_le_mul (hPair P) hOne (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity))
  rw [mul_one] at hInner
  exact (prepend_norm _ _).trans
    (mul_le_mul (hPair energyPair) hInner (ContinuousMultilinearMap.opNorm_nonneg _) (by positivity))

/-- Continuity of the weighted removal Gram follows by integrating its
degree-six coefficient, keeping both wave slots in the integral. -/
theorem newtonCenterGram_continuous
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) :
    Continuous (newtonCenterGram L hw hwC) := by
  obtain ⟨K, _, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨_, hLoc⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hWave (u v : GramPhase) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u v
  let D := ‖weakHilbert‖ ^ 2
  have hWaveB (u v : GramPhase) : (∫ b, ‖L.wave b u‖ * ‖L.wave b v‖) ≤ D * ‖u‖ * ‖v‖ := by
    refine (hWave u v).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm v)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [D]; ring)
  let P : GramPair := energyPair.comp (realMultiplier hw hwC)
  let cap := (‖energyPair‖ * K ^ 2) * (‖P‖ * K ^ 2)
  let Q (b : Space3) := gramDensity (L.localize b) P
  let T (b : Space3) := prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (Q b)
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hK := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have hPair (B : GramPair) (u v : GramPhase) :
      Continuous (fun b => B (L.localize b u) (L.localize b v)) :=
    (B.continuous.comp (hK u)).clm_apply (hK v)
  have hTerm (u : Fin 6 → GramPhase) :=
    coefficient_integrability L Q (C := cap) (fun b => gramDensity_norm P (hLoc b).1)
      (fun x y => (hWave x y).1) hWaveB u (by
        apply Continuous.aestronglyMeasurable
        simp only [Q, gramDensity, prepend_apply,
          ContinuousLinearMap.bilinearComp_apply, ContinuousMultilinearMap.uncurry0_apply, mul_one]
        exact (centerHalfPair_continuous L hU _ _).mul ((hPair energyPair _ _).mul (hPair P _ _)))
  let G := trialCenterIntegrateMultilinear T (fun u => (hTerm u).1) (cap * D) (fun u => (hTerm u).2)
  refine (G.cont.comp (continuous_pi fun _ => continuous_id)).congr ?_
  intro x
  change G (fun _ => x) = newtonCenterGram L hw hwC x
  unfold G newtonCenterGram
  rw [trialCenterIntegrateMultilinear_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  have hWaveEq : ((2 : ℝ)⁻¹ • centerPair (L.wave b)) x x = ‖L.wave b x‖ ^ 2 := by
    simp only [smul_apply, smul_eq_mul]
    rw [centerPair_apply, real_inner_self_eq_norm_sq]
    ring
  simp only [T, Q, gramDensity, prepend_apply, Fin.tail_def,
    ContinuousLinearMap.bilinearComp_apply, ContinuousMultilinearMap.uncurry0_apply, mul_one]
  rw [hWaveEq, energyPair_diagonal]
  rfl

private theorem localized_weighted_energy {y : Amp} (hy : X 2 y) (b : Space3) :
    (∑ i : Component, ∫ k, w k * ‖coordinates 0 (DS.translate (-b) y) i k‖ ^ 2) =
      (2 : ℝ)⁻¹ * trialWeakPhasePair (realMultiplier hw hwC (trialStrongPoint hy)) (trialStrongPoint hy) := by
  let hY := (amplitude_norm_of_X hy).1
  let hZ := trialAmplitude_x_zero ((amplitude_norm_of_X (Geometry.X_translate hy (-b))).1)
  have hI (i : Component) : Integrable (fun k => w k * ‖y k i‖ ^ 2) volume := by
    refine (((hY.1 i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul M).mono'
      (hw.aestronglyMeasurable.mul ((hY.1 i).aestronglyMeasurable.norm.pow 2)) ?_
    exact ae_of_all _ fun k => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hwC k) (sq_nonneg _)
  rw [realMultiplier_physical hw hwC hy, trialWeakPhasePair_physical, pair_weight_move,
    window_weight_pair, show (2 : ℝ)⁻¹ * (2 * (∫ k, w k * ScalarModel.sq y k)) =
      (∫ k, w k * ScalarModel.sq y k) by ring]
  simp only [ScalarModel.sq, Finset.mul_sum, integral_finsetSum _ (fun i _ => hI i)]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [coordinates_ae hZ i] with k hk
  rw [hk]
  simp only [xWeight, weightedAmp, pow_zero, one_smul, DS.translate, Pi.smul_apply,
    smul_eq_mul, norm_mul, translate_cis_norm, one_mul]

/-- The strong Gram has exactly the original Cartesian position integral.
Recentring affects neither quadratic frequency weight. -/
theorem newtonCenterGram_physical {y : Amp} (hy : X 2 y) :
    (newtonCenterGram L hw hwC (trialStrongPoint hy) : ℂ) =
      ∫ b, ((newtonPositionIntensity θ y b * trialFreeColumnEnergy
        (newtonCenteredColumn (fun s => η (A⁻¹ • s)) θ θ' y b) : ℝ) : ℂ) *
        ((∑ i : Component, ∫ k, w k *
          ‖newtonCenteredColumn (fun s => η (A⁻¹ • s)) θ θ' y b i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [newtonCenterGram, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  obtain ⟨hl, he, _⟩ := L.localize_apply b hy
  have hEnergy : trialFreeColumnEnergy
      (newtonCenteredColumn (fun s => η (A⁻¹ • s)) θ θ' y b) =
      strongFree (trialStrongPoint hl) := by
    rw [newtonCenteredColumn, strongFree]
    change _ = trialFreeColumnEnergy (trialDeweightCoordinates (coordinates 2 _))
    rw [trialDeweightCoordinates_physical hl,
      trialFreeColumnEnergy_physical (amplitude_norm_of_X (Geometry.X_translate hl (-b))).1,
      trialFreeColumnEnergy_physical (amplitude_norm_of_X hl).1, pairAmp_translate_self]
  have hWave : ‖L.wave b (trialStrongPoint hy)‖ ^ 2 = newtonPositionIntensity θ y b := by
    rw [PiLp.norm_sq_eq_of_L2, newtonPositionIntensity]
    simp only [L.wave_apply]
  dsimp only
  rw [← he, hWave, hEnergy, newtonCenteredColumn, localized_weighted_energy hw hwC hl b]
  push_cast
  ring

end QG.Scalar.Laboratory
