import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitQuadratic
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum

/-! The fixed and developed coefficients act on the same unprojected
reached rate product in the quadratic Duhamel term. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum

set_option maxHeartbeats 2300000 in
theorem exists_reached_quadratic_expression_le_of_split_coefficient (m : ℕ) (hm : 3 ≤ m) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧
    ∀ {c : Constants} {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (s n : ℕ) (u : CylinderReducedState) (C C₀ : CylinderL1)
      (j : ReducedComponent) (k l : ReducedRate) {B E F Bc Hc : ℝ},
    0 ≤ B → 0 ≤ E → 0 ≤ F → 0 ≤ Bc → 0 ≤ Hc →
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun p ξ => v (p,ξ))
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
    let T := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    N ((reducedQuadratic c 0 j k l : ℂ) • T + cylinderConvolution C T) ≤
      ENNReal.ofReal (J * F * B * E +
        K * ((‖reducedQuadratic c 0 j k l‖ + Bc) * B * E + Hc * B^2)) := by
  obtain ⟨K,hK,hQuad⟩ := exists_eLpNorm_cylinderQuadratic_le m hm
  let G : ℝ≥0∞ := (Fintype.card (Fin (2*m) → Option Index) : ℝ≥0∞) * 2^(2*m)
  let M := max 1 (Real.exp (Real.log (2 * ((2*m : ℕ) : ℝ)) * ((2*m : ℕ) : ℝ)^2))
  let J := (2:ℝ)^m * G.toReal * M * 2
  have hG : G ≠ ∞ := by dsimp [G]; finiteness
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  refine ⟨K.toReal,J,ENNReal.toReal_nonneg,by dsimp only [J]; positivity,?_⟩
  intro c ε hε hε₁ s n u C C₀ j k l B E F Bc Hc hB hE hF hBc hHc N D v w
    hv hw hvr hwr hEv hEw hF₀ hDs hDr hDH T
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
  have hSplit : (reducedQuadratic c 0 j k l : ℂ) • T + cylinderConvolution C T =
      cylinderConvolution C₀ T + A := by
    have hConv : cylinderConvolution C T = cylinderConvolution C₀ T + cylinderConvolution D T := by
      conv_lhs => rw [show C = C₀ + D by dsimp only [D]; abel]
      rw [map_add, add_apply]
    rw [hConv]
    dsimp only [A]
    abel
  rw [hSplit]
  exact (carrierRescaledNorm_add_le ε m _ _).trans ((add_le_add hFixed hDeveloped).trans_eq
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
theorem exists_eLpNorm_cylinderUndividedQuadraticCut_frozen_le (r : ℕ) (hr : 3 ≤ r) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧
      ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
        (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (j : ReducedComponent) {B E F₀ : ℝ} (Ba Ha : ReducedRate → ReducedRate → ℝ),
      0 ≤ B → 0 ≤ E → 0 ≤ F₀ → (∀ k l, 0 ≤ Ba k l) → (∀ k l, 0 ≤ Ha k l) →
      let A := configurationSources s n a u
      let C (k l : ReducedRate) := normalizedCylinderCoefficient s (undividedCoefficientTail P M s A (.inr (j,k,l)))
      let C₀ (k l : ReducedRate) := normalizedCylinderCoefficient s (undividedCoefficientTail P M s a (.inr (j,k,l)))
      let D k l := C k l-C₀ k l
      let v (k : ReducedRate) := u (.inr k)
      let T (k l : ReducedRate) := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
      let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
        ((reducedQuadratic c 0 j k l : ℂ) • T k l + cylinderConvolution (C k l) (T k l)))
      (∀ k t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) t x).re‖ ≤ B) →
      (∀ k, ModeConjugateSymmetric (carrierCutJetDensity n (v k))) →
      (∀ k, carrierRescaledNorm ε r (fun l ξ => cylinderCut n (v k) (l,ξ)) ≤ ENNReal.ofReal E) →
      (∀ k l, eLpNorm (cylinderRescaledMode ε r (fun j ξ => C₀ k l (j,ξ))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal F₀) →
      (∀ k l t x, ‖(evalMode 0 (fun j ξ => D k l (j,ξ)) t x).re‖ ≤ Ba k l) →
      (∀ k l, ModeConjugateSymmetric (fun j ξ => D k l (j,ξ))) →
      (∀ k l, carrierRescaledNorm ε r (fun j ξ => D k l (j,ξ)) ≤ ENNReal.ofReal (Ha k l)) →
      carrierRescaledNorm ε r (fun j ξ => F (j,ξ)) ≤
        ∑ k : ReducedRate, ∑ l : ReducedRate,
          ENNReal.ofReal (J*F₀*B*E + K*((‖reducedQuadratic c 0 j k l‖ + Ba k l) * B * E + Ha k l * B^2)) := by
  obtain ⟨K,J,hK,hJ,hPair⟩ := exists_reached_quadratic_expression_le_of_split_coefficient r hr
  refine ⟨K,J,hK,hJ,?_⟩
  intro c P M s n ε hε hε₁ a u j B E F₀ Ba Ha hB hE hF₀ hBa hHa A C C₀ D v T F hSup hReal hHigh hCF hCSup hCReal hCHigh
  let q (k l : ReducedRate) : CylinderL2 :=
    (reducedQuadratic c 0 j k l : ℂ) • T k l + cylinderConvolution (C k l) (T k l)
  let R (x : CylinderL2) := carrierRescaledNorm ε r (fun l ξ => x (l,ξ))
  let price (k l : ReducedRate) :=
    ENNReal.ofReal (J*F₀*B*E + K*((‖reducedQuadratic c 0 j k l‖ + Ba k l) * B * E + Ha k l * B^2))
  have hBound (k l : ReducedRate) : R (q k l) ≤ price k l :=
    hPair hε hε₁ s n u (C k l) (C₀ k l) j k l hB hE hF₀ (hBa k l) (hHa k l)
      (hSup k) (hSup l) (hReal k) (hReal l) (hHigh k) (hHigh l)
      (hCF k l) (hCSup k l) (hCReal k l) (hCHigh k l)
  change R (cylinderCut n (∑ k, ∑ l, q k l)) ≤ ∑ k, ∑ l, price k l
  calc
    _ ≤ R (∑ k, ∑ l, q k l) := carrierRescaledNorm_cut_le ε r n _
    _ ≤ ∑ k, R (∑ l, q k l) := carrierRescaledNorm_sum_le ε r _ _
    _ ≤ ∑ k, ∑ l, price k l := Finset.sum_le_sum fun k _ =>
      (carrierRescaledNorm_sum_le ε r _ (q k)).trans (Finset.sum_le_sum fun l _ => hBound k l)

end QG.Scalar.Geometry.AuxiliaryPrice
