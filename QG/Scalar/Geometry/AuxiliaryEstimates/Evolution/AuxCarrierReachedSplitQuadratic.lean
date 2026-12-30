import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux

/-! The fixed and developed coefficients act on the same unprojected
reached rate product in the quadratic Duhamel term. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private split_coefficient_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux
open private formalTaylorTail_lt_top from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

set_option maxHeartbeats 2300000 in
theorem exists_reached_quadratic_le_of_split_coefficient (m : ℕ) (hm : 3 ≤ m) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧
    ∀ {c : Constants} {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (P : ReducedTaylorData c) (s n : ℕ) (Z : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (C₀ : CylinderL1)
      (j : ReducedComponent) (k l : ReducedRate) {B E F Bc Hc : ℝ},
    0 ≤ B → 0 ≤ E → 0 ≤ F → 0 ≤ Bc → 0 ≤ Hc →
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun p ξ => v (p,ξ))
    let C := normalizedCylinderCoefficient s (coefficientTail P s Z (.inr (j,k,l)))
    let D := C - C₀
    let v := u (.inr k)
    let w := u (.inr l)
    (∀ t x, ‖(evalMode 0 (fun p ξ => cylinderCut n v (p,ξ)) t x).re‖ ≤ B) →
    (∀ t x, ‖(evalMode 0 (fun p ξ => cylinderCut n w (p,ξ)) t x).re‖ ≤ B) →
    ModeConjugateSymmetric (carrierCutJetDensity n v) →
    ModeConjugateSymmetric (carrierCutJetDensity n w) →
    N (cylinderCut n v) ≤ ENNReal.ofReal E →
    N (cylinderCut n w) ≤ ENNReal.ofReal E →
    eLpNorm (cylinderRescaledMode ε m (fun p ξ => C₀ (p,ξ))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal F →
    (∀ t x, ‖(evalMode 0 (fun p ξ => D (p,ξ)) t x).re‖ ≤ Bc) →
    ModeConjugateSymmetric (fun p ξ => D (p,ξ)) →
    carrierRescaledNorm ε m (fun p ξ => D (p,ξ)) ≤ ENNReal.ofReal Hc →
    N (accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l))
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤
      ENNReal.ofReal (J * F * B * E +
        K * ((‖reducedQuadratic c 0 j k l‖ + Bc) * B * E + Hc * B^2)) := by
  obtain ⟨K,hK,hQuad⟩ := exists_eLpNorm_cylinderQuadratic_le m hm
  let G : ℝ≥0∞ := (Fintype.card (Fin (2*m) → Option Index) : ℝ≥0∞) * 2^(2*m)
  let M := max 1 (Real.exp (Real.log (2 * ((2*m : ℕ) : ℝ)) * ((2*m : ℕ) : ℝ)^2))
  let J := (2:ℝ)^m * G.toReal * M * 2
  have hG : G ≠ ∞ := by dsimp [G]; finiteness
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  refine ⟨K.toReal,J,ENNReal.toReal_nonneg,by dsimp only [J]; positivity,?_⟩
  intro c ε hε hε₁ P s n Z u C₀ j k l B E F Bc Hc hB hE hF hBc hHc N C D v w
    hv hw hvr hwr hEv hEw hF₀ hDs hDr hDH
  let p := rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)
  let T := accelerationToCylinder s p
  have hEv' : (N (cylinderCut n v)).toReal ≤ E := by
    simpa only [ENNReal.toReal_ofReal hE] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hEv
  have hEw' : (N (cylinderCut n w)).toReal ≤ E := by
    simpa only [ENNReal.toReal_ofReal hE] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hEw
  have hT : N T ≤ ENNReal.ofReal (G.toReal * M * (2 * (B*E))) := by
    refine (eLpNorm_cylinderRescaledMode_reachedRateProduct_le s n v w ε m hB hB hv hw hvr hwr).trans ?_
    change G * ENNReal.ofReal (M * (B * (N (cylinderCut n w)).toReal + (N (cylinderCut n v)).toReal * B)) ≤ _
    rw [← ENNReal.ofReal_toReal hG, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      have hSum : B * (N (cylinderCut n w)).toReal + (N (cylinderCut n v)).toReal * B ≤ 2 * (B*E) := by
        linarith only [mul_le_mul_of_nonneg_left hEw' hB,mul_le_mul_of_nonneg_right hEv' hB]
      simpa only [mul_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSum hM) (show 0 ≤ G.toReal from ENNReal.toReal_nonneg))
  have hFixed : N (cylinderConvolution C₀ T) ≤ ENNReal.ofReal (J * F * B * E) := by
    refine (eLpNorm_cylinderRescaledMode_convolution_le ε m C₀ T).trans
      ((mul_le_mul' le_rfl (mul_le_mul' hF₀ hT)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^m)]
    congr 1
    dsimp only [J]
    ring
  let A : CylinderL2 := (reducedQuadratic c 0 j k l : ℂ) • T + cylinderConvolution D T
  have hDeveloped := hQuad (c := c) D s n hε hε₁ u j k l hB hE hBc hHc
    hv hw hvr hwr hEv' hEw' hDs hDr hDH
  change N A ≤ K * _ at hDeveloped
  rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hDeveloped
  have hSplit : accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l)) p) =
      cylinderConvolution C₀ T + A := by
    rw [accelerationToCylinder_applyCoefficient_eq]
    change (reducedQuadratic c 0 j k l : ℂ) • T + cylinderConvolution C T = _
    have hConv : cylinderConvolution C T = cylinderConvolution C₀ T + cylinderConvolution D T := by
      conv_lhs => rw [show C = C₀ + D by dsimp only [D]; abel]
      rw [map_add, add_apply]
    rw [hConv]
    dsimp only [A]
    abel
  change N (accelerationToCylinder s (applyCoefficient P s Z (.inr (j,k,l)) p)) ≤ _
  rw [hSplit]
  exact (carrierRescaledNorm_add_le ε m _ _).trans ((add_le_add hFixed hDeveloped).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)

set_option maxHeartbeats 2300000 in
/-- The actual quadratic term has separate contributions from its flat
coefficient, the entrance tail and the developed coefficient increment. -/
theorem exists_reached_quadratic_split_row {c : Constants}
    (P : ReducedTaylorData c) (m : ℕ) (hm : 3 ≤ m)
    (j : ReducedComponent) (k l : ReducedRate) :
    ∃ K J L : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ 0 ≤ L ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      {B E F F₀ : ℝ}, 0 ≤ B → 0 ≤ E → 0 ≤ F₀ → F₀ ≤ F →
    let Z := configurationSources s n a u
    let q : ReducedCoefficient := .inr (j,k,l)
    let C := normalizedCylinderCoefficient s (coefficientTail P s Z q)
    let C₀ := normalizedCylinderCoefficient s (coefficientTail P s a q)
    let v := u (.inr k)
    let w := u (.inr l)
    let H := carrierReachedConfigurationHigh ε m n u
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun p ξ => v (p,ξ))
    P.Fits s Z → P.Fits s a →
    (∀ p, modeSourceNorm (2*m) 1 (sourceDensity s (a p)) ≤ ENNReal.ofReal F₀) →
    (∀ p, modeSourceNorm 0 1 (sourceDensity s (Z p)) ≤ ENNReal.ofReal F) →
    (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal F) ≤ (P.inner q : ℝ≥0∞) →
    ModeConjugateSymmetric (fun p ξ => C (p,ξ)) →
    ModeConjugateSymmetric (fun p ξ => C₀ (p,ξ)) →
    (∀ t x, ‖(evalMode 0 (fun p ξ => C (p,ξ)) t x).re‖ ≤ B) →
    (∀ t x, ‖(evalMode 0 (fun p ξ => C₀ (p,ξ)) t x).re‖ ≤ B) →
    ModeConjugateSymmetric (carrierCutJetDensity n v) →
    ModeConjugateSymmetric (carrierCutJetDensity n w) →
    (∀ t x, ‖(evalMode 0 (fun p ξ => cylinderCut n v (p,ξ)) t x).re‖ ≤ B) →
    (∀ t x, ‖(evalMode 0 (fun p ξ => cylinderCut n w (p,ξ)) t x).re‖ ≤ B) →
    N (cylinderCut n v) ≤ ENNReal.ofReal E →
    N (cylinderCut n w) ≤ ENNReal.ofReal E →
    N (accelerationToCylinder s (applyCoefficient P s Z q
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))) ≤
      ENNReal.ofReal (J * L * F₀ * B * E +
        K * ((‖reducedQuadratic c 0 j k l‖ + 2*B) * B * E + L * H * B^2)) := by
  let q : ReducedCoefficient := .inr (j,k,l)
  let r := P.inner q
  have hr := P.inner_pos q
  have hP := (P.inner_lt q).trans_le (P.hasSeries q).r_le
  let W := ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ReducedComponent : ℝ≥0∞) *
    ∑' t : ℕ, ‖P.series q (t+1)‖ₑ * (r : ℝ≥0∞)^t)
  have hW : W < ∞ := ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top (P.series q) hr hP))
  obtain ⟨K,J,hK,hJ,hQuad⟩ := exists_reached_quadratic_le_of_split_coefficient m hm
  refine ⟨K,J,W.toReal,hK,hJ,ENNReal.toReal_nonneg,?_⟩
  intro ε hε hε₁ s n a u B E F F₀ hB hE hF₀ hFF Z q' C C₀ v w H N
    hZ ha h₀ h₁ hfit hCr hC₀r hCs hC₀s hvr hwr hv hw hEv hEw
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hFit₀ : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^(2*m))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal F₀) ≤ (r : ℝ≥0∞) := by
    rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hFF))).trans ?_
    exact (le_mul_of_one_le_left bot_le (by norm_num : 1 ≤ (6 : ℝ≥0∞))).trans
      (by simpa only [mul_assoc] using hfit)
  have hFixed : eLpNorm (cylinderRescaledMode ε m (fun p ξ => C₀ (p,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal (W.toReal * F₀) := by
    exact (eLpNorm_entrance_normalizedTaylor_weighted_one_le (P.series q) hr hP hε' m s a h₀ hFit₀ (ha q)).trans_eq
      (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hW.ne])
  have hIncr : carrierRescaledNorm ε m (fun p ξ => (C-C₀) (p,ξ)) ≤ ENNReal.ofReal (W.toReal*H) := by
    rw [carrierRescaledNorm_sub_coefficient_eq]
    exact (carrierRescaledNorm_reached_normalizedTaylor_difference_le (P.series q) hr hP hε' m s n a u
      ENNReal.ofReal_lt_top h₁ (fun p => (h₀ p).trans (ENNReal.ofReal_le_ofReal hFF)) hfit (hZ q) (ha q)).trans_eq
        (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hW.ne])
  have hSup (θ x) : ‖(evalMode 0 (fun p ξ => (C-C₀) (p,ξ)) θ x).re‖ ≤ 2*B := by
    simp only [← cylinderL1Readout_apply, map_sub, Complex.sub_re]
    have h := (norm_sub_le _ _).trans (add_le_add (hCs θ x) (hC₀s θ x))
    simpa only [two_mul, cylinderL1Readout_apply] using h
  refine (hQuad hε hε₁ P s n Z u C₀ j k l hB hE (by positivity) (by positivity)
    (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hv hw hvr hwr hEv hEw hFixed
    hSup (split_coefficient_reality hCr hC₀r) hIncr).trans_eq ?_
  congr 1
  dsimp only [H, carrierReachedConfigurationHigh]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
