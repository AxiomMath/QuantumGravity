import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformOrderTenCoupledBudgetSubintervalFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalConfiguration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingScale

/-! Physical rates, phase means and configurations on shorter signed bootstrap intervals. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem exists_eventually_carrierReached_bootstrap_physical_prices_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {η : ℝ} (hη : 0 < η)
    {T Binit B₀ : ℝ} (hT : 0 ≤ T) (hBinit : 0 ≤ Binit) (hB₀ : 0 ≤ B₀)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ⊤) (hC₁ : C₁ < ⊤) :
    ∃ G CM CZ : ℝ, ∃ δF : ℝ≥0∞, 0 ≤ G ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 < δF ∧ ∀ᶠ S : ℝ in atTop,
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
      carrierReachedMeanRate n (u t) ≤ CM*(S^η*μ^2) ∧
      (∀ q θ x, ‖reachedConfigurationReadout s n q θ x a (u t)‖ ≤ CZ*(S^η*μ^2)) ∧
      ∀ q j x, |carrierPhaseMean (2 * Real.pi)
        (fun θ => reachedConfigurationReadout s n q θ x a (u t) j)| ≤ CZ*(S^η*μ^2) := by
  obtain ⟨δ,Kjet,hδ,hKjet,hBudget⟩ := exists_uniform_carrierReachedMeanSpatial_budget_of_orderTen_on_subinterval_fixed_chart P M s
  obtain ⟨G,CW,CD,C,δF,hG,hCW,hCD,hC,hδF,hBudget⟩ := hBudget T Binit hT hBinit
  let CM := CW + (‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal+C₁.toReal) + (1+T)*(C+1)*T)
  let A := ‖(auxFourierNormalization : ℂ)‖ * C₀.toReal
  let CZ := A + CM*T + (G + CM + (2+6*Real.pi))*(2*Real.pi)
  let J := max CD ((1+T)*C)
  let κ := min η (1/4)
  have hκ : 0 < κ := lt_min hη (by norm_num)
  have hκhalf : κ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hκle : κ ≤ η := min_le_left _ _
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have hJ : 0 ≤ J := hCD.trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCZ : 0 ≤ CZ := by dsimp only [CZ]; positivity
  have hGrowth := eventually_exp_carrierGronwall_le_rpow (mul_nonneg hJ hT) hκ
  obtain ⟨Kg,hKg,hGradient⟩ := exists_eventually_carrierReached_forcingGradient_le
  have hGradientScale := eventually_carrierReached_forcing_scale
    (D := 2 * Kg) (G := 0) (C := 0) le_rfl
  refine ⟨G,CM,CZ,δF,hG,hCM,hCZ,hδF,?_⟩
  filter_upwards [eventually_carrierUniformOrderTen_scale (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hKjet) hδ,
    hGrowth, hGradientScale, (tendsto_weakScale_power hκhalf).eventually_lt_const zero_lt_one,
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with S hScale hGrowth hGradientScale hκμ hμone hLog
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
  have hSpos := zero_lt_one.trans hS
  have hQ : 1 ≤ Q := hS.le.trans hSQ
  have hQpos := zero_lt_one.trans_le hQ
  have hSκ : 1 ≤ S^κ := Real.one_le_rpow hS.le hκ.le
  have hSη : S^κ ≤ S^η := Real.rpow_le_rpow_of_exponent_le hS.le hκle
  have hMul : 1 ≤ Q*μ := by
    calc
      1 ≤ S^(1/2 : ℝ) := Real.one_le_rpow hS.le (by norm_num)
      _ = S*S^(-1/2 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one S]
        rw [← Real.rpow_add hSpos]
        congr 1
        norm_num
      _ ≤ Q*μ := mul_le_mul hSQ
        (le_mul_of_one_le_right (Real.rpow_nonneg hSpos.le _) (Real.one_le_rpow hLog (by norm_num)))
        (Real.rpow_nonneg hSpos.le _) hQpos.le
  have hPriceGrad : Kg*(ε^10)⁻¹*max cap (2*cap) ≤ Q*μ := by
    rw [max_eq_right (show cap ≤ 2*cap by linarith only [hCap])]
    convert (hGradientScale Q hSQ hQmax).1 using 1
    ring
  have hGrad := hGradient s hs hε hε₁ Q hQ hCap hCap₂ hμ hμone.le hB₀ hPriceGrad le_rfl
  filter_upwards [hBudget,hGrad] with n hn hnGrad
  intro r hr a u z₀ v₀ U V ha hz₀ hU hV hUS hVS hVinit hMatch hEntry hGrad₀ h₀ hFlow
  let g₀ (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hu : ContinuousOn u (Ioo (-r) r) := fun τ hτ =>
    (hFlow τ hτ).1.continuousAt.continuousWithinAt
  have hBound t ht := hn hr a u z₀ g₀ v₀ U V hC₀ hC₁ ha hz₀ hU hV hUS hVS hVinit
    hMatch hEntry hu (fun j => congrFun h₀ (.inl j)) (fun k => congrFun h₀ (.inr k)) (by
      intro τ hτ
      obtain ⟨hDeriv,hReal,hP,hM,hMass,hProj,hComp,hZ,hHigh,hRates⟩ := hFlow τ hτ
      have hD k := hasDerivAt_pi.mp hDeriv k
      have hGradient i j : u τ (.inr (i.succ,j)) =
          cylinderCutDerivative Q n i (cylinderCut n (z₀ j) + u τ (.inl j)) := by
        rw [hComp j i,hGrad₀ j i,map_add]
      exact ⟨hReal,hP,hM,hMass,hProj,fun j => ⟨hD (.inl j),fun i => hGradient i j,hD (.inr (0,j))⟩,
        fun i j => hComp j i,hZ,hHigh,hRates⟩) t (abs_lt.mpr ht)
  have hMean (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      carrierReachedMeanRate n (u t) ≤ CM*(S^κ*μ^2) := by
    have hW : 0 ≤ carrierReachedSpatialRate n (u t) / μ :=
      div_nonneg (carrierReachedSpatialRate_nonneg n (u t)) hμ.le
    have hExp : Real.exp (J*(1+Q*μ^2)*|t|) ≤ S^κ := by
      refine (Real.exp_le_exp.mpr ?_).trans (hGrowth Q hQmax)
      have hDate : |t| ≤ T := (abs_lt.mpr ht).le.trans hr
      calc
        _ ≤ J*(1+Q*μ^2)*T := mul_le_mul_of_nonneg_left hDate (by positivity)
        _ = _ := by ring
    have h := (le_add_of_nonneg_left hW).trans
      ((hBound t ht).2.trans (mul_le_mul_of_nonneg_left hExp hCM))
    exact ((div_le_iff₀ (sq_pos_of_pos hμ)).mp h).trans_eq (by ring)
  have hEntrance j x : |(carrierMeanReadout (sourceDensity s (a j)) x).re| ≤ A*μ^2 := by
    have hEq := cylinder_ae_section ((hz₀ j).symm.trans (hU j))
    have h := carrierMeanReadout_enorm_le x
      (sourceDensity_measurable s (a j) 0).aestronglyMeasurable
    rw [modeSourceNorm_congr_ae hEq] at h
    have hh' := h.trans
      (mul_le_mul' le_rfl ((modeSourceNorm_order_mono (show 0 ≤ 45 by decide) 1 _).trans
        (hUS j)))
    refine (Complex.abs_re_le_norm _).trans ?_
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.mul_ne_top hC₀.ne ENNReal.ofReal_ne_top)) hh'
    simpa only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (sq_nonneg μ), A,
      mul_assoc] using hh
  intro t ht
  have hKμ : S^κ * μ ≤ 1 := hκμ.le
  have hSquare' : μ^2 ≤ S^κ * μ^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hSκ (sq_nonneg μ)
  have hPriceMono : S^κ * μ^2 ≤ S^η * μ^2 := mul_le_mul_of_nonneg_right hSη (sq_nonneg μ)
  have hDate : |t| ≤ T := (abs_lt.mpr ht).le.trans hr
  have hMeanConfig q j x : |carrierPhaseMean (2 * Real.pi)
      (fun θ => reachedConfigurationReadout s n q θ x a (u t) j)| ≤
      (A + CM*T)*(S^κ*μ^2) :=
    (abs_carrierPhaseMean_reachedConfigurationReadout_le s n q a u
      (fun j => congrFun h₀ (.inl j))
      (fun τ hτ j => hasDerivAt_pi.mp (hFlow τ hτ).1 (.inl j))
      hEntrance hMean ht j x).trans (calc
        _ ≤ A*(S^κ*μ^2) + (CM*(S^κ*μ^2))*T :=
          add_le_add (mul_le_mul_of_nonneg_left hSquare' hA)
            (mul_le_mul_of_nonneg_left hDate (by positivity))
        _ = _ := by ring)
  have hRaw := (hBound t ht).1
  have hLocal := (hFlow t ht).2.2.2.2.2.2
  obtain ⟨hTail,hOrd⟩ := hnGrad a (u t) g₀ hMatch hEntry
    (fun i j => hLocal.1 j i) hLocal.2.2.1 hLocal.2.2.2
  let O := (G + CM + (2+6*Real.pi))*(2*Real.pi)
  have hO : 0 ≤ O := by dsimp only [O]; positivity
  have hMeanConfig' q j x := (hMeanConfig q j x).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hO) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hPriceMono hCZ))
  refine ⟨fun k θ x => by simpa only [Real.norm_eq_abs] using hRaw k (x,θ),
    (hMean t ht).trans (mul_le_mul_of_nonneg_left hPriceMono hCM), ?_, hMeanConfig'⟩
  intro q θ x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let φ := θ + q * x 2
  have hRead : reachedConfigurationReadout s n q θ x a (u t) j =
      reachedConfigurationReadout s n 0 φ x a (u t) j := by
    unfold reachedConfigurationReadout
    exact congrArg Complex.re (by
      simpa only [φ, zero_mul, sub_zero] using
        (evalMode_change_carrier 0 q θ x (sourceDensity s (configurationSources s n a (u t) j))).symm)
  have hOsc := abs_reachedConfigurationReadout_sub_phaseMean_le s n (by omega : 0 < s)
    hQpos (mul_nonneg hG hμ.le)
    (show 0 ≤ (CM*(S^κ*μ^2) + (1+6*Real.pi)*μ^2) + μ^2 by positivity)
    a (u t) j (v₀ ((2 : Axis).succ,j)) x (hLocal.1 j 2)
    (fun ψ => (hRaw ((2 : Axis).succ,j) (x,ψ)).1)
    (fun ψ => (show |(evalMode 0 (phaseModeDerivative 0 2
      (sourceDensity s (configurationSources s n a (u t) j))) ψ x).re| ≤ _ from
      hOrd j 2 ψ x).trans (add_le_add (hMean t ht) le_rfl))
    (fun ψ => hTail 2 j ψ x) φ
  have hCMμ : CM*(S^κ*μ^2) ≤ CM*μ := calc
    _ = CM*((S^κ*μ)*μ) := by ring
    _ ≤ CM*μ := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKμ hμ.le) hCM
  have hμsq : μ^2 ≤ μ := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hμone.le hμ.le
  have hOscNumerator : G*μ + (CM*(S^κ*μ^2) + (1+6*Real.pi)*μ^2) + μ^2 ≤
      (G+CM+(2+6*Real.pi))*μ := by
    linarith only [hCMμ, hμsq,
      mul_le_mul_of_nonneg_left hμsq (by positivity : 0 ≤ 1+6*Real.pi)]
  have hOscBound : _ ≤ O*μ^2 := hOsc.trans (calc
    _ ≤ ((G+CM+(2+6*Real.pi))*μ)/Q*(2*Real.pi) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hOscNumerator hQpos.le) (by positivity)
    _ ≤ O*μ^2 := by
      have hμQ : μ/Q ≤ μ^2 := (div_le_iff₀ hQpos).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hMul hμ.le])
      calc
        _ = O*(μ/Q) := by rw [mul_div_assoc]; dsimp only [O]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hμQ hO)
  rw [hRead, Real.norm_eq_abs]
  let m := carrierPhaseMean (2 * Real.pi) (fun ψ => reachedConfigurationReadout s n 0 ψ x a (u t) j)
  calc
    _ = |(reachedConfigurationReadout s n 0 φ x a (u t) j - m) + m| := by rw [sub_add_cancel]
    _ ≤ O*μ^2 + (A+CM*T)*(S^κ*μ^2) := (abs_add_le _ _).trans
      (add_le_add hOscBound (hMeanConfig 0 j x))
    _ ≤ CZ*(S^κ*μ^2) := by
      dsimp only [CZ]
      calc
        _ ≤ O*(S^κ*μ^2) + (A+CM*T)*(S^κ*μ^2) :=
          add_le_add (mul_le_mul_of_nonneg_left hSquare' hO) le_rfl
        _ = _ := by dsimp only [O]; ring
    _ ≤ CZ*(S^η*μ^2) := mul_le_mul_of_nonneg_left hPriceMono hCZ

end QG.Scalar.Geometry.AuxiliaryPrice
