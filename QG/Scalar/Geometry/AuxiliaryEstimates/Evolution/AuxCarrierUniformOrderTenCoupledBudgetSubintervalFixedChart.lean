import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCoupledBudgetRatePricesSubintervalFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformReachedRatesSubintervalFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices

/-! Uniform-constant coupled mean and spatial bounds from the real reached
tenth-order orbit and the original order-one Fourier entrance price. -/

noncomputable section
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 14000000

theorem exists_uniform_carrierReachedMeanSpatial_budget_of_orderTen_on_subinterval_fixed_chart
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ Kjet : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧
    ∀ (T Binit : ℝ), 0 ≤ T → 0 ≤ Binit → ∃ G CW CD C : ℝ, ∃ δF : ℝ≥0∞,
      0 ≤ G ∧ 0 ≤ CW ∧ 0 ≤ CD ∧ 0 ≤ C ∧ 0 < δF ∧
    (2 ≤ s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B₀ η : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → 1 ≤ L → 0 ≤ B₀ → 0 < η →
    (1 + 6 * Real.pi) * L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
    Kjet * (ε ^ (10 : ℕ))⁻¹ * max H E ≤ L →
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T → ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ : ReducedComponent → CylinderL2) (g₀ : Axis → ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2)
      (U : ReducedComponent → ModeDensity) (V : ReducedRate → ModeDensity) {C₀ C₁ : ℝ≥0∞},
    C₀ < ⊤ → C₁ < ⊤ →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => U j p.1 p.2) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => V k p.1 p.2) →
    (∀ j, modeSourceNorm 45 1 (U j) ≤ C₀ * ENNReal.ofReal (μ ^ 2)) →
    (∀ j, CarrierSlowBound Q 1 (V (0,j)) (C₁ * ENNReal.ofReal (μ ^ 2))) →
    (∀ k, modeSourceNorm 1 1 (V k) ≤ ENNReal.ofReal (Binit * μ)) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    (∀ b j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    ContinuousOn u (Ioo (-r) r) →
    (∀ j, u 0 (.inl j) = 0) →
    (∀ k, u 0 (.inr k) = cylinderCut n (v₀ k)) →
    (∀ τ ∈ Ioo (-r) r,
      let Z := configurationSources s n a (u τ)
      (u τ).FourierReal ∧ P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
      (∀ k, cylinderCut n (u τ k) = u τ k) ∧
      (∀ j, HasDerivAt (fun y => u y (.inl j)) (u τ (.inr (0,j))) τ ∧
        (∀ b : Axis, u τ (.inr (b.succ,j)) =
          cylinderCutDerivative Q n b (cylinderCut n (z₀ j) + u τ (.inl j))) ∧
        HasDerivAt (fun y => u y (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u τ) (.inr (0,j))) τ) ∧
      (∀ b j, u τ (.inr (b.succ,j)) =
        cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u τ (.inl j))) ∧
      ‖Z‖ₑ < δF ∧
      (∀ j, eLpNorm (cylinderRescaledMode ε 5 (sourceDensity s (Z j))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (H * μ ^ 2)) ∧
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u τ (.inr k)) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (E * μ))) →
    ∀ t, |t| < r →
    let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
    let K := max CD ((1 + T) * C)
    (∀ (k : ReducedRate) (p : Space3 × ℝ),
      |(cylinderCutReadout n 0 p.2 p.1 (u t (.inr k))).re| ≤ G * μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u t (.inr k)))).re| ≤
        G * Q * μ) ∧
    carrierReachedSpatialRate n (u t) / μ + carrierReachedMeanRate n (u t) / μ ^ 2 ≤
      (CW + CB) * Real.exp (K * (1 + Q * μ ^ 2) * |t|)) := by
  obtain ⟨δr,Kr,δR,hδr,hKr,hδR,hRates⟩ := exists_uniform_reached_cutoff_rate_prices_of_orderTen_on_subinterval_fixed_chart P M s
  obtain ⟨δm,Km,hδm,hKm,hMean⟩ := exists_carrierReachedMeanSpatial_budget_of_orderTen_of_rate_prices_on_subinterval_fixed_chart P M s
  obtain ⟨Ki,hKi,hInit⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  let Kjet := max Kr Km
  refine ⟨min δr δm,Kjet,lt_min hδr hδm,hKr.trans (le_max_left _ _),?_⟩
  intro T Binit hT hBinit
  let G₀ := Ki * Binit
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  obtain ⟨G₁,hG₁,hRates⟩ := hRates T G₀ hT hG₀
  let G := max G₀ G₁
  obtain ⟨CW,CD,C,δM,hCW,hCD,hC,hδM,hMean⟩ := hMean G T (hG₀.trans (le_max_left _ _)) hT
  refine ⟨G,CW,CD,C,min δR δM,hG₀.trans (le_max_left _ _),hCW,hCD,hC,lt_min hδR hδM,?_⟩
  intro hs ε hε hε₁ Q hQ H E μ L B₀ η hH hE hμ hL hB₀ hη hScale hSmall hPrice
  have hLS : L ^ 2 * μ ≤ 1 := by
    refine le_trans ?_ hScale
    rw [mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] :
      1 ≤ 1 + 6 * Real.pi) (by positivity : 0 ≤ L ^ 2 * μ)
  have hRates := hRates hs hε hε₁ Q hQ hH hE hμ hL hB₀ hLS
    (hSmall.trans_le (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Kr Km) (by positivity))
      (hH.trans (le_max_left _ _))).trans hPrice)
  have hMean := hMean hs hε hε₁ Q hQ hH hE hμ hL hB₀ hη hScale
    (hSmall.trans_le (min_le_right _ _))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Kr Km) (by positivity))
      (hH.trans (le_max_left _ _))).trans hPrice)
  filter_upwards [hRates,hMean] with n hnR hnM
  intro r hr a u z₀ g₀ v₀ U V C₀ C₁ hC₀ hC₁ ha hz hU hV hUC hVC hVC₁ hg₀ hB hu hzinit hvinit hFlow
    t ht CB K
  let W (v : CylinderL2) (p : Space3 × ℝ) := (cylinderCutReadout n 0 p.2 p.1 v).re
  let L₃ := cylinderCutDerivative Q n 2
  have hF τ (hτ : τ ∈ Ioo (-r) r) := hFlow τ hτ
  have hInit' k p := hInit Q hQ n (v₀ k) (V k) (mul_nonneg hBinit hμ.le) (hV k) (hVC₁ k) p
  have hProj k : cylinderCut n (u 0 (.inr k)) = cylinderCut n (v₀ k) := by rw [hvinit,cylinderCut_idem]
  have hRead k (p : Space3 × ℝ) :
      W (u 0 (.inr k)) p = W (v₀ k) p := by simp only [W,cylinderCutReadout_apply,hProj]
  have hReadD k (p : Space3 × ℝ) (q : ℝ) (i : Axis) :
      W (cylinderCutDerivative q n i (u 0 (.inr k))) p =
        W (cylinderCutDerivative q n i (v₀ k)) p := by
    simp only [hvinit,cylinderCutDerivative_cut_input]
  have hRinit (k : ReducedRate) (p : Space3 × ℝ) :
      |W (u 0 (.inr k)) p| ≤ G₀ * μ ∧ |W (L₃ (u 0 (.inr k))) p| ≤ G₀ * Q * μ := by
    rw [hRead,show L₃ (u 0 (.inr k)) = cylinderCutDerivative Q n 2 (u 0 (.inr k)) from rfl,hReadD]
    exact ⟨((hInit' k p).1.trans_eq (by dsimp only [G₀]; ring)),
      ((hInit' k p).2.2.trans_eq (by dsimp only [G₀]; ring))⟩
  have hUrate := hnR hr a u z₀ (g₀ 2) ha hz (hg₀ 2) (hB 2) hu
    (fun τ hτ => by
      obtain ⟨hf,hp,hm,hM,hCut,hD,hG,hSmall,hZ,hV⟩ := hF τ hτ
      exact ⟨hf,hp,hM,fun j => (hD j).1,fun j => (hD j).2.2,fun i j => (hD j).2.1 i,
        hG 2,hSmall.trans_le (min_le_left _ _),hZ,hV⟩) hRinit
  have hRate (τ : ℝ) (hτ : τ ∈ Ioo (-r) r) (k : ReducedRate) (p : Space3 × ℝ) :
      |W (u τ (.inr k)) p| ≤ G * μ ∧ |W (L₃ (u τ (.inr k))) p| ≤ G * Q * μ :=
    let h := hUrate τ hτ k p
    ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le),
      h.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hQ)) hμ.le)⟩
  refine ⟨fun k p => hRate t (abs_lt.mp ht) k p,
    hnM hr a u z₀ (fun j => v₀ (0,j)) g₀ U (fun j => V (0,j)) hC₀ hC₁ ha hz hU
      (fun j => hV (0,j)) hUC hVC hg₀ hB hu (fun j => ⟨hzinit j,hvinit (0,j)⟩) ?_ ?_ ?_ t ht⟩
  · intro τ hτ
    obtain ⟨hf,hp,hm,hM,hCut,hD,hG,hSmall,hZ,hV⟩ := hF τ hτ
    exact ⟨hf,hp,hm,hM,hCut,hD,hG,hSmall.trans_le (min_le_right _ _),hZ,hV⟩
  · intro τ hτ p k
    exact hRate τ hτ k p
  · intro p k i
    change |W (cylinderCutDerivative 0 n i (u 0 (.inr k))) p| ≤ G * μ
    rw [hReadD]
    refine ((hInit' k p).2.1 i).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le

end QG.Scalar.Geometry.AuxiliaryPrice
