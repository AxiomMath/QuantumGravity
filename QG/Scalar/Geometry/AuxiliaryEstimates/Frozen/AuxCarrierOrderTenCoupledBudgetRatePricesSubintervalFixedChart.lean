import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenSpatialBudgetRatePricesSubintervalFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMeanFromOrderTen

/-! The coupled signed phase-mean and spatial-rate bound on the reached
tenth-order orbit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 12000000

theorem exists_carrierReachedMeanSpatial_budget_of_orderTen_of_rate_prices_on_subinterval_fixed_chart
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ Kjet : ℝ, 0 < δ ∧ 0 ≤ Kjet ∧
    ∀ (G T : ℝ), 0 ≤ G → 0 ≤ T → ∃ CW CD C : ℝ, ∃ δF : ℝ≥0∞, 0 ≤ CW ∧ 0 ≤ CD ∧ 0 ≤ C ∧ 0 < δF ∧
    (2 ≤ s → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {H E μ L B₀ η : ℝ}, 0 ≤ H → 0 ≤ E → 0 < μ → 1 ≤ L → 0 ≤ B₀ → 0 < η →
    (1 + 6 * Real.pi) * L ^ 2 * μ ≤ 1 → L * μ ^ 2 < δ →
    Kjet * (ε ^ (10 : ℕ))⁻¹ * max H E ≤ L →
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T → ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ v₀ : ReducedComponent → CylinderL2) (g₀ : Axis → ReducedComponent → CylinderL2)
      (U V : ReducedComponent → ModeDensity) {C₀ C₁ : ℝ≥0∞},
    C₀ < ⊤ → C₁ < ⊤ →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => U j p.1 p.2) →
    (∀ j, ⇑(v₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
    (∀ j, modeSourceNorm 45 1 (U j) ≤ C₀ * ENNReal.ofReal (μ ^ 2)) →
    (∀ j, CarrierSlowBound Q 1 (V j) (C₁ * ENNReal.ofReal (μ ^ 2))) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    (∀ b j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b j (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    ContinuousOn u (Ioo (-r) r) →
    (∀ j, u 0 (.inl j) = 0 ∧ u 0 (.inr (0,j)) = cylinderCut n (v₀ j)) →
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
    (∀ τ ∈ Ioo (-r) r, ∀ (p : Space3 × ℝ) (k : ReducedRate),
      |(cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re| ≤ G * μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 (u τ (.inr k)))).re| ≤ G * Q * μ) →
    (∀ (p : Space3 × ℝ) (k : ReducedRate) (i : Axis),
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u 0 (.inr k)))).re| ≤ G * μ) →
    ∀ t, |t| < r →
    let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
    let K := max CD ((1 + T) * C)
    carrierReachedSpatialRate n (u t) / μ + carrierReachedMeanRate n (u t) / μ ^ 2 ≤
      (CW + CB) * Real.exp (K * (1 + Q * μ ^ 2) * |t|)) := by
  obtain ⟨δs,Ks,δS,hδs,hKs,hδS,hSpatial⟩ := exists_carrierReachedSpatialRate_signed_budget_of_orderTen_of_rate_prices_on_subinterval_fixed_chart P M s
  obtain ⟨δm,Km,Ke,hδm,hKm,hKe,hPhysical⟩ :=
    exists_carrierMeanReadout_reachedFlatForcing_majorant_from_orderTen c
  let Kjet := max Ks Km
  obtain ⟨δM,hδM,hMean⟩ := eventually_carrierReachedMeanRate_spatial_budget_of_orderTen_fixed_chart P M s
  refine ⟨min δs δm,Kjet,lt_min hδs hδm,hKs.trans (le_max_left _ _),?_⟩
  intro G T hG hT
  obtain ⟨CW,CD,hCW,hCD,hSpatial⟩ := hSpatial G T hG hT
  obtain ⟨C,hC,hPhysical⟩ := hPhysical G hG
  obtain ⟨δP,hδP,hPhysical⟩ := hPhysical P s
  refine ⟨CW,CD,C,min δS (min δP δM),hCW,hCD,hC,lt_min hδS (lt_min hδP hδM),?_⟩
  intro hs ε hε hε₁ Q hQ H E μ L B₀ η hH hE hμ hL hB₀ hη hScale hSmall hPrice
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hKs' : Ks ≤ Kjet := le_max_left _ _
  have hKm' : Km ≤ Kjet := le_max_right _ _
  have hLS : L ^ 2 * μ ≤ 1 := by
    refine le_trans ?_ hScale
    rw [mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] :
      1 ≤ 1 + 6 * Real.pi) (by positivity : 0 ≤ L ^ 2 * μ)
  have hSpatial := hSpatial hs hε hε₁ Q hQ hH hE hμ hL hB₀
    hScale (hSmall.trans_le (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKs' (by positivity))
      (hH.trans (le_max_left _ _))).trans hPrice)
  have hMean := hMean hε hε₁ hQ₀ (H := ENNReal.ofReal (H * μ ^ 2)) (E := ENNReal.ofReal (E * μ))
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hμ hη
  have hbase : Tendsto (fun n : ℕ => 1 + (n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => Ke * (1 + (n : ℝ) ^ 2)⁻¹ * B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      ((tendsto_inv_atTop_zero.comp hbase).const_mul Ke).mul_const B₀
  filter_upwards [hSpatial,hMean,hlim.eventually_lt_const hμ] with n hnSpatial hnMean hnTail
  intro r hr a u z₀ v₀ g₀ U V C₀ C₁ hC₀ hC₁ ha hz hU hV hUC hVC hg₀ hB hu h0 hFlow hUniform hOrdEntry t ht CB K
  let W τ := carrierReachedSpatialRate n (u τ)
  have hW : ContinuousOn W (Ioo (-r) r) :=
    (continuous_carrierReachedSpatialRate n).comp_continuousOn hu
  have hW₀ τ (_hτ : τ ∈ Ioo (-r) r) : 0 ≤ W τ :=
    carrierReachedSpatialRate_nonneg n (u τ)
  have hF τ (hτ : τ ∈ Ioo (-r) r) := hFlow τ hτ
  have hZcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.2.1
  have hVcap τ hτ := (hF τ hτ).2.2.2.2.2.2.2.2.2
  have hr₀ := (abs_nonneg t).trans ht.le
  refine (hnMean a u z₀ v₀ U V hC₀ hC₁ hU hV hUC hVC hr₀ hC hCD hCW W hW hW₀ hu h0
    (fun τ hτ => ⟨(hF τ hτ).2.1,(hF τ hτ).2.2.1,(hF τ hτ).2.2.2.2.1,(hF τ hτ).2.2.2.2.2.1⟩)
    ?_ (hnSpatial hr a u z₀ g₀ ha hz hg₀ hB hu ?_ hUniform hOrdEntry) t ht).trans ?_
  rotate_left 2
  · have hCB : ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) +
        (1 + r) * (C + η) * r ≤ CB := by
      dsimp only [CB]
      gcongr
    have hK : max CD ((1 + r) * C) ≤ K := by
      dsimp only [K]
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hC)
    have hPriceExp : 0 ≤ (1 + Q*μ^2) * |t| := by positivity
    have hExp : Real.exp (max CD ((1 + r) * C) * (1 + Q * μ ^ 2) * |t|) ≤
        Real.exp (K * (1 + Q * μ ^ 2) * |t|) := by
      rw [mul_assoc, mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hPriceExp)
    exact mul_le_mul (add_le_add_right hCB CW) hExp (Real.exp_nonneg _) (by dsimp only [CB]; positivity)
  · intro τ hτ
    have h := hF τ hτ
    have hSmall' := h.2.2.2.2.2.2.2.1
    refine ⟨hSmall'.trans_le ((min_le_right _ _).trans (min_le_right _ _)),h.2.2.2.1,
      hZcap τ hτ,hVcap τ hτ,?_⟩
    intro j x
    refine hPhysical hs Q hε hε₁ hμ.le hL hLS (hSmall.trans_le (min_le_right _ _)) hH hE
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm' (by positivity))
        (hH.trans (le_max_left _ _))).trans hPrice)
      n a (u τ) (g₀ 2) j x hB₀ (hW₀ τ hτ) h.2.1
      (hSmall'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ha h.1
      (h.2.2.2.2.2.2.1 2) (hg₀ 2) (hB 2) hnTail.le (hZcap τ hτ) (hVcap τ hτ) ?_ ?_
    · intro θ k
      simpa only [realEnvelopeMode, cylinderCutReadout_apply] using (hUniform τ hτ (x,θ) k).1
    · intro θ i k
      let w (p : Space3 × ℝ) (b : ReducedRate) :=
        (cylinderCutReadout n 0 p.2 p.1 (u τ (.inr b))).re
      have hw : ContDiff ℝ 1 w := contDiff_pi.mpr fun b =>
        contDiff_cylinderCutReadout_unshifted n 1 (u τ (.inr b))
      have hp := abs_cylinderCutReadout_ordinaryRate_le_carrierReachedSpatialRate n (u τ) i k x θ
      rw [← envelopeLineD_cylinderCutReadout n (u τ (.inr k)) (x,θ) i] at hp
      rw [← envelopeLineD_apply (hw.differentiable one_ne_zero (x,θ))] at hp
      simpa only [w, realEnvelopeMode, cylinderCutReadout_apply] using hp
  · intro τ hτ
    have h := hF τ hτ
    exact ⟨h.1,h.2.1,h.2.2.2.1,fun j => (h.2.2.2.2.2.1 j).1,
      fun j => (h.2.2.2.2.2.1 j).2.2,fun b j => (h.2.2.2.2.2.1 j).2.1 b,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1.trans_le (min_le_left _ _),
      hZcap τ hτ,hVcap τ hτ⟩

end QG.Scalar.Geometry.AuxiliaryPrice
