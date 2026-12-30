import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenCoupledBudgetSubintervalFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenScale

/-! Raw rate and phase mean prices on every shorter signed bootstrap interval. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6500000 in
theorem exists_eventually_carrierReached_bootstrap_low_prices_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {T Binit B₀ : ℝ} (hT : 0 ≤ T) (hBinit : 0 ≤ Binit) (hB₀ : 0 ≤ B₀)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ⊤) (hC₁ : C₁ < ⊤) :
    ∃ G CM : ℝ, ∃ δF : ℝ≥0∞, 0 ≤ G ∧ 0 ≤ CM ∧ 0 < δF ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ {r : ℝ}, r ≤ T →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (U : ReducedComponent → ModeDensity) (V : ReducedRate → ModeDensity),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => U j p.1 p.2) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => V k p.1 p.2) →
    (∀ j, modeSourceNorm 45 1 (U j) ≤ C₀ * ENNReal.ofReal (μ^2)) →
    (∀ j, CarrierSlowBound Q 1 (V (0,j)) (C₁ * ENNReal.ofReal (μ^2))) →
    (∀ k, modeSourceNorm 1 1 (V k) ≤ ENNReal.ofReal (Binit*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) →
    (∀ t ∈ Ioo (-r) r,
      let Z := configurationSources s n a (u t)
      HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧ (u t).FourierReal ∧
      P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ ≤ 1/2 ∧
      (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j))) ∧
      ‖Z‖ₑ < δF ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (cap*μ^2)) ∧
      (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u t (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal ((2*cap)*μ))) →
    ∀ t ∈ Ioo (-r) r,
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u t (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u t (.inr k)))).re‖ ≤ G*Q*μ) ∧
      carrierReachedMeanRate n (u t) ≤ CM*(S^(1/4000 : ℝ)*μ^2) := by
  obtain ⟨δ,Kjet,hδ,hKjet,hBudget⟩ := exists_uniform_carrierReachedMeanSpatial_budget_of_orderTen_on_subinterval_fixed_chart P M s
  obtain ⟨G,CW,CD,C,δF,hG,hCW,hCD,hC,hδF,hBudget⟩ := hBudget T Binit hT hBinit
  let CM := CW + (‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal+C₁.toReal) + (1+T)*(C+1)*T)
  let J := max CD ((1+T)*C)
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have hJ : 0 ≤ J := hCD.trans (le_max_left _ _)
  have hGrowth := eventually_exp_carrierGronwall_le_rpow (mul_nonneg hJ hT)
    (show (0 : ℝ) < 1/4000 by norm_num)
  refine ⟨G,CM,δF,hG,hCM,hδF,?_⟩
  filter_upwards [eventually_carrierUniformOrderTen_scale (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hKjet) hδ,
    hGrowth] with S hScale hGrowth
  intro Q hSQ hQmax ε μ cap
  obtain ⟨hS,hε,hε₁,hμ,hL,hPrice,hScale,hSmall⟩ := hScale
  have hCap : 0 ≤ cap := Real.rpow_nonneg (zero_lt_one.trans hS).le _
  have hCap₂ : 0 ≤ 2*cap := by positivity
  have hPrice' : Kjet*(ε^10)⁻¹*max cap (2*cap) ≤ (1+2*Kjet)*S^(3/200 : ℝ) := by
    rw [max_eq_right (show cap ≤ 2*cap by linarith only [hCap])]
    convert hPrice using 1
    ring
  have hBudget := hBudget hs hε hε₁ Q (hS.le.trans hSQ) hCap hCap₂ hμ hL hB₀
    (show (0 : ℝ) < 1 by norm_num) hScale hSmall hPrice'
  filter_upwards [hBudget] with n hn
  intro r hr a u z₀ v₀ U V ha hz₀ hU hV hUS hVS hVinit hMatch hEntry hGrad₀ h₀ hFlow t ht
  let g₀ (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hu : ContinuousOn u (Ioo (-r) r) := fun τ hτ =>
    (hFlow τ hτ).1.continuousAt.continuousWithinAt
  obtain ⟨hRates,hCombined⟩ := hn hr a u z₀ g₀ v₀ U V hC₀ hC₁ ha hz₀ hU hV hUS hVS hVinit
    hMatch hEntry hu (fun j => congrFun h₀ (.inl j)) (fun k => congrFun h₀ (.inr k)) (by
      intro τ hτ
      obtain ⟨hDeriv,hReal,hP,hM,hMass,hProj,hComp,hZ,hHigh,hRates⟩ := hFlow τ hτ
      have hD k := hasDerivAt_pi.mp hDeriv k
      have hGradient i j : u τ (.inr (i.succ,j)) =
          cylinderCutDerivative Q n i (cylinderCut n (z₀ j) + u τ (.inl j)) := by
        rw [hComp j i,hGrad₀ j i,map_add]
      exact ⟨hReal,hP,hM,hMass,hProj,fun j => ⟨hD (.inl j),fun i => hGradient i j,hD (.inr (0,j))⟩,
        fun i j => hComp j i,hZ,hHigh,hRates⟩) t (abs_lt.mpr ht)
  refine ⟨fun k θ x => by simpa only [Real.norm_eq_abs] using hRates k (x,θ),?_⟩
  have hW : 0 ≤ carrierReachedSpatialRate n (u t) / μ :=
    div_nonneg (carrierReachedSpatialRate_nonneg n (u t)) hμ.le
  have hExp : Real.exp (J*(1+Q*μ^2)*|t|) ≤ S^(1/4000 : ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans (hGrowth Q hQmax)
    have hDate : |t| ≤ T := (abs_lt.mpr ht).le.trans hr
    have hQ₀ : 0 ≤ Q := (zero_lt_one.trans hS).le.trans hSQ
    calc
      _ ≤ J*(1+Q*μ^2)*T := mul_le_mul_of_nonneg_left hDate (by positivity)
      _ = _ := by ring
  have hMean := (le_add_of_nonneg_left hW).trans (hCombined.trans (mul_le_mul_of_nonneg_left hExp hCM))
  exact ((div_le_iff₀ (sq_pos_of_pos hμ)).mp hMean).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
