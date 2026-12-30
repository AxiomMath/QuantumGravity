import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenAnalyticGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassPrice

/-! The mass coefficient from the actual Taylor system, split between the
fixed weighted Fourier L¹ entrance and the developed weighted Fourier L² difference. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries
open private cylinderMassTail_eval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private split_coefficient_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

set_option maxHeartbeats 3500000 in
theorem exists_carrierReached_mass_frozen_split {m : ℕ} (M : ReducedMassTaylor) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ {s : ℕ} (_hs : 0 < s) (n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      {h h₀ D : ℝ≥0∞}, h ≤ δ → h₀ ≤ h → D < ∞ →
    let Z := configurationSources s n a u
    let B := cylinderMassSource M s Z
    let B₀ := cylinderMassSource M s a
    M.Fits s Z → M.Fits s a →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ t x, (fun j => (evalMode Q (sourceDensity s (Z j)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ t x, (fun j => (evalMode Q (sourceDensity s (a j)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ i k, modeSourceNorm 0 1 (liftedCoefficientInputs s Q i Z k) ≤ h) →
    (∀ i k, modeSourceNorm (2*m) 1 (liftedCoefficientInputs s Q i a k) ≤ h₀) →
    (∀ i k, carrierRescaledNorm ε m (liftedCoefficientInputs s Q i Z k -
      liftedCoefficientInputs s Q i a k) ≤ D) →
    ((fun p => B (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (B p)) ∧
    ModeConjugateSymmetric (fun l k => (B-B₀) (l,k)) ∧
    carrierDividedCoefficientPrice ε Q m B₀ ≤ K*h₀ ∧
    carrierRescaledNorm ε m (fun l ξ => (B-B₀) (l,ξ)) ≤
      K*ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u) ∧
    (∃ dD : Axis → CylinderL1,
      (∀ i, ⇑(dD i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i (B-B₀)) ∧
      (∀ i, ModeConjugateSymmetric (fun l k => dD i (l,k))) ∧
      (∀ i, carrierRescaledNorm ε m (fun l k => dD i (l,k)) ≤ K*D)) := by
  obtain ⟨d,L,hd,hL,hGrad⟩ := exists_normalizedAnalyticTailDerivative_frozen_split M.hasSeries m
  let r := M.inner
  have hr := M.inner_pos
  have hP := M.inner_lt.trans_le M.hasSeries.r_le
  let W := ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ReducedComponent : ℝ≥0∞) *
    ∑' t : ℕ, ‖M.series (t+1)‖ₑ * (r : ℝ≥0∞)^t)
  have hW : W < ∞ := ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top M.series hr hP))
  let C := ENNReal.ofReal (3 * (2:ℝ)^m)
  let N : ℝ≥0∞ := (Fintype.card ReducedComponent : ℕ)
  let A := 6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4:ℝ)^m)) * N
  have hA : A ≠ ∞ := by dsimp [A,N]; finiteness
  let d₀ := ENNReal.ofReal ((r : ℝ) / (A.toReal + 1))
  have hd₀ : 0 < d₀ := ENNReal.ofReal_pos.mpr (div_pos (by exact_mod_cast hr) (by positivity))
  have hdFit : A*d₀ ≤ (r : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      A.toReal * ((r : ℝ) / (A.toReal + 1)) ≤ (A.toReal+1) * ((r : ℝ) / (A.toReal + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r := by field_simp
  let K := max (max W L) (C*(W + (Fintype.card Axis : ℝ≥0∞)*L))
  have hK : K < ∞ := by
    exact max_lt (max_lt hW hL) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hW,ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hL⟩))
  refine ⟨min d d₀,K,lt_min hd hd₀,hK,?_⟩
  intro ε hε s hs n Q a u h h₀ D hSmall hh₀ hD Z B B₀ hZ ha hZr har hZball haball hLow hFixed hDiff
  have hFit : (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
      (N * h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_right (hSmall.trans (min_le_right _ _)) A).trans hdFit
  have hFit₀ : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^(2*m))) *
      (N * h₀) ≤ (r : ℝ≥0∞) := by
    rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    exact (mul_le_mul' (le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞) ≤ 6))
      (mul_le_mul' le_rfl hh₀)).trans hFit
  let tail (X : ReducedComponent → HarmonicLp 1) :=
    (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum X
  have hTail (X : ReducedComponent → HarmonicLp 1) (hX : M.Fits s X)
      (hXr : ∀ j, ModeConjugateSymmetric (sourceDensity s (X j)))
      (hXball : ∀ t x, (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) M.radius) (t : ℝ) (x : Space3) :
      evalMode Q (sourceDensity s (tail X)) t x =
        ((reducedMassPerturbation (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) -
          reducedMassPerturbation 0 : ℝ) : ℂ) := by
    rw [reducedMassPerturbation_zero, sub_zero]
    exact cylinderMassTail_eval M s Q t x hX _ (fun j => evalMode_eq_ofReal_re (hXr j) t x) (hXball t x)
  have hReality (X : ReducedComponent → HarmonicLp 1) (hX : M.Fits s X)
      (hXr : ∀ j, ModeConjugateSymmetric (sourceDensity s (X j)))
      (hXball : ∀ t x, (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) M.radius) :
      ModeConjugateSymmetric (fun l k => cylinderMassSource M s X (l,k)) := by
    let b := cylinderMassSource M s X
    refine modeConjugateSymmetric_of_real_evalMode Q (cylinderL1_readout_measurable b)
      ((cylinderL1_readout_modeNorm b).trans_lt enorm_lt_top) (fun t x => ?_)
    have hEval : evalMode Q (fun l k => b (l,k)) t x =
        (auxFourierNormalization : ℂ) *
          ((reducedMassPerturbation (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) -
            reducedMassPerturbation 0 : ℝ) : ℂ) := by
      change evalMode Q (fun l k => normalizedCylinderCoefficient s (tail X) (l,k)) t x = _
      rw [evalMode_congr_ae Q t x (cylinder_ae_section (normalizedCylinderCoefficient_ae s (tail X))),
        evalMode_const_mul, hTail X hX hXr hXball]
    rw [hEval]
    simp [Complex.conj_ofReal]
  have hBr := hReality Z hZ hZr hZball
  have hB₀r := hReality a ha har haball
  let dZ (i : Axis) := normalizedCylinderCoefficientDerivative s hs Q i (tail Z)
  let da (i : Axis) := normalizedCylinderCoefficientDerivative s hs Q i (tail a)
  have hGrad' (i : Axis) := hGrad hε hs Q i Z a (tail Z) (tail a) (hSmall.trans (min_le_left _ _))
    hh₀ hD (hTail Z hZ hZr hZball) (hTail a ha har haball) hZr har hZball haball (hLow i) (hFixed i) (hDiff i)
  have hA₀ (i : Axis) :
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => cylinderDerivativeDensity Q i B₀ (l,ξ)))
        1 phaseFrequencyMeasure ≤ L*h₀ := by
    have he := normalizedCylinderCoefficientDerivative_ae s hs Q i (tail a)
    have he' : cylinderRescaledMode ε m (fun l ξ => da i (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (fun l ξ => cylinderDerivativeDensity Q i B₀ (l,ξ)) :=
      he.mono fun p hp => by
        change da i (p.1,p.2) = cylinderDerivativeDensity Q i B₀ (p.1,p.2) at hp
        simp only [cylinderRescaledMode,hp]
    rw [← eLpNorm_congr_ae he']
    exact (hGrad' i).2.2.1
  have hFixedB : eLpNorm (cylinderRescaledMode ε m (fun l ξ => B₀ (l,ξ))) 1 phaseFrequencyMeasure ≤ W*h₀ :=
    eLpNorm_entrance_normalizedTaylor_weighted_one_le M.series hr hP hε m s a
      (fun j => hFixed 0 (false,j)) hFit₀ ha
  have hK₁ : W ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₂ : L ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨?_,split_coefficient_reality hBr hB₀r,?_,?_,?_⟩
  · change (fun p : PhaseFrequency => B (-p.1,-p.2)) =ᵐ[phaseFrequencyMeasure]
      fun p => star (B (p.1,p.2))
    exact cylinder_ae_of_mode
      (fun _ => (Lp.stronglyMeasurable B).measurable.comp
        (measurable_const.prodMk (show Measurable (fun k : Space3 => -k) from measurable_neg)))
      (fun _ => continuous_star.measurable.comp ((Lp.stronglyMeasurable B).measurable.comp
        (measurable_const.prodMk (measurable_id : Measurable (id : Space3 → Space3))))) hBr
  · refine (carrierDividedCoefficientPrice_le_gradient ε Q m B₀).trans
      ((mul_le_mul' le_rfl (add_le_add hFixedB (Finset.sum_le_sum fun i _ => hA₀ i))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc _ L, ← add_mul, ← mul_assoc]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  · rw [carrierRescaledNorm_sub_coefficient_eq]
    refine (carrierRescaledNorm_reached_normalizedTaylor_difference_le M.series hr hP hε m s n a u
      (hSmall.trans_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top))
      (fun j => hLow 0 (false,j)) (fun j => (hFixed 0 (false,j)).trans hh₀) hFit hZ ha).trans ?_
    exact mul_le_mul' hK₁ le_rfl
  · let dD (i : Axis) := dZ i - da i
    refine ⟨dD,fun i => ?_,fun i => split_coefficient_reality (hGrad' i).1 (hGrad' i).2.1,
      fun i => ((hGrad' i).2.2.2).trans (mul_le_mul' hK₂ le_rfl)⟩
    filter_upwards [Lp.coeFn_sub (dZ i) (da i),
      normalizedCylinderCoefficientDerivative_ae s hs Q i (tail Z),
      normalizedCylinderCoefficientDerivative_ae s hs Q i (tail a)] with p h₁ h₃ h₄
    change (dD i) p = _ at h₁
    change dZ i p = _ at h₃
    change da i p = _ at h₄
    rw [h₁, Pi.sub_apply, h₃, h₄]
    simp only [cylinderDerivativeDensity, show normalizedCylinderCoefficient s (tail Z) = B from rfl,
      show normalizedCylinderCoefficient s (tail a) = B₀ from rfl, Pi.sub_apply, mul_sub]

end QG.Scalar.Geometry.AuxiliaryPrice
