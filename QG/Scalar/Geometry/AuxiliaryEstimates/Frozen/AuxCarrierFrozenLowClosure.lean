import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenSignedMixedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenOrdinaryLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenOrbitContinuity
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenInitialCaps
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

/-! The frozen Newton and signed integral estimates yield ordinary order 44
on the uniform cutoff limit of the same reached orbit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private measurable_cylinderL2Density from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
/-- The estimates concern the L² configuration increment and rate. The
full configuration density retains its separate frozen L¹ part. -/
theorem exists_eventually_carrierReached_ordinary_fortyFour_of_newton_split_and_entrance_prices
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B B₀ Binit T ρ L₀ γ η : ℝ} {C₁ : ℝ≥0∞}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000) (hη : 44*γ < η)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hBinit : 0 ≤ Binit) (hC₁ : C₁ < ⊤)
    (hρ : 0 < ρ) (hρT : ρ < T) (hL₀ : 0 ≤ L₀)
    {s : ℕ} (hs : 2 ≤ s) (hs₃ : s ≤ 3) :
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
    let ε := S ^ (-γ)
    let μ := weakScale S
    let D := Icc (-ρ) ρ
    let I := Ioo (-T) T
    ∀ (a : ReducedComponent → HarmonicLp 1)
      (u : ℕ → ℝ → CylinderReducedState) (v : ℝ → CylinderReducedState)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (gTail : Axis → ReducedComponent → CylinderL2)
      (V G : ReducedComponent → ModeDensity),
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
    P.Fits s a → M.Fits s a →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L₀*μ^2)) →
    (∀ θ x, let y j := (evalMode 0 (sourceDensity s (a j)) θ x).re
      (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (B*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j l, Measurable (V j l)) → (∀ j l, Measurable (G j l)) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
    (∀ j, ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p => G j p.1 p.2) →
    (∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2))) →
    (∀ j, modeSourceNorm 1 1 (G j) ≤ ENNReal.ofReal (Binit*μ)) →
    (∀ j, CarrierSlowBound Q 1 (G j) (C₁ * ENNReal.ofReal (μ^2))) →
    TendstoUniformlyOn u v atTop D →
    (∀ᶠ n : ℕ in atTop,
      let Z t := configurationSources s n a (u n t)
      let z t θ x := reachedConfigurationReadout s n Q θ x a (u n t)
      let time t := cylinderUndividedTimeTail P M s (Z t)
      let w (t : ℝ) (k : ReducedRate) := u n t (.inr k)
      u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j)) ∧
      (∀ i j, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤
        ENNReal.ofReal (B * μ^2)) ∧
      (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (w 0 k) (l,ξ)) ≤
        ENNReal.ofReal (B*μ)) ∧
      (∀ t ∈ I, HasDerivAt (u n) (cylinderCompressedField P M s n Q a (u n t)) t) ∧
      (∀ t ∈ I, (u n t).FourierReal ∧ P.Fits s (Z t) ∧ M.Fits s (Z t) ∧
        (∀ θ x k, z t θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        (∀ θ x, z t θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
        ‖cylinderMassSource M s (Z t)‖ < 1 ∧
        (∑ b, ∑ k, ‖time t b k‖) ≤ 1/2 ∧
        (∀ θ x, (reducedInverse (z t θ x)).IsSymm)) ∧
      (∀ t ∈ I, (∀ k, cylinderCut n (u n t k) = u n t k) ∧
        (∀ j (i : Axis), w t (i.succ,j) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j))))) →
    (∀ t ∈ D, ∀ j : ReducedComponent,
      eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inl j) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (S^η*μ^2)) ∧
    (∀ t ∈ D, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (2*S^η*μ)) := by
  have hT := (hρ.trans hρT).le
  obtain ⟨G₀,CM,hG₀,hCM,hLow⟩ :=
    exists_eventually_carrierReached_bootstrap_low_prices_of_frozen_split P M hs hs₃ hT
      (hBinit.trans (le_max_left Binit B)) hL₀ hB₀ (half_pos hγ) hC₁
  obtain ⟨CE,CH,C,δF,hCE,hCH,hC,hδF,hSigned⟩ :=
    exists_eventually_carrierReachedHigh_signed_integral_bounds_of_newton_split
      P M hγ hγ₁ hB hB₀ hG₀ (hρ.trans hρT).le hCM hL₀ hs
  let d : ℝ≥0∞ := min δF 1
  have hd : 0 < d := lt_min hδF zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hdtop : d < ∞ := hd₁.trans_lt (by norm_num)
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hdtop.ne
  have hSmall := eventually_carrierConfigurationSources_projected_orderTen_fits
    P M hs₃ (le_max_right L₀ (1 : ℝ)) hdR
  filter_upwards [hSigned,hLow,eventually_carrierReached_initial_caps_fortyFour hB,
    eventually_carrierReached_ordinary_fortyFour_of_frozen_signed_bootstrap hC hCE hCH hρ hρT hγ.le hη,
    hSmall,eventually_ge_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_le_const zero_lt_one]
    with S hSigned hLow hInit hConsumer hSmall hS hμ₁
  intro Q hSQ hQmax ε μ D I a u v z₀ v₀ gTail V G
    ha hMoment hPa hMa hFixed hBall hLift hMatch hEntry hV hG hz hv hV₀ hG₂ hG₁ hGslow hUniform hData
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hA (j : ReducedComponent) : ‖a j‖ ≤ max L₀ 1 * μ := by
    have hc : 0 ≤ max L₀ 1 * μ := mul_nonneg (hL₀.trans (le_max_left _ _)) hμ
    apply (ENNReal.ofReal_le_ofReal_iff hc).mp
    rw [ofReal_norm,← modeSourceNorm_sourceDensity s]
    refine (modeSourceNorm_order_mono (show s ≤ 44 by omega) 1 _).trans ((hFixed j).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    calc
      L₀*μ^2 ≤ L₀*μ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ) hL₀
      _ ≤ max L₀ 1 * μ := mul_le_mul_of_nonneg_right (le_max_left _ _) hμ
  let e := S ^ (-1/2000 : ℝ)
  have he : 0 ≤ e := Real.rpow_nonneg (zero_le_one.trans hS) _
  have heε : e ≤ ε := Real.rpow_le_rpow_of_exponent_le hS (by linarith only [hγ₁])
  let time n t := cylinderUndividedTimeTail P M s (configurationSources s n a (u n t))
  let w (n : ℕ) (t : ℝ) (k : ReducedRate) := u n t (.inr k)
  let H n t := B*μ^2 + carrierReachedConfigurationHigh ε 22 n (u n t)
  refine hConsumer Q ((zero_le_one.trans hS).trans hSQ) hQmax u v time H hUniform ?_
  filter_upwards [hSigned Q hSQ hQmax,hLow Q hSQ hQmax,hData] with n hnSigned hnLow hnData
  obtain ⟨h₀,hgrad₀,hTail,hRate₀,hFlow,hChart,hOrbit⟩ := hnData
  have hU : ContinuousOn (u n) I :=
    fun t ht => (hFlow t ht).continuousAt.continuousWithinAt
  have hE := continuousOn_carrierReached_symmetric_energy P M s n 22 ε Q a (u n) I hFlow
    (fun t ht => ⟨(hChart t ht).2.1,(hChart t ht).2.2.1⟩)
  have hH : ContinuousOn (H n) I := continuousOn_const.add
    ((continuous_carrierReachedConfigurationHigh ε 22 n).comp_continuousOn hU)
  have hInc (t : ℝ) (_ht : t ∈ I) : carrierReachedConfigurationHigh ε 22 n (u n t) ≤ H n t :=
    le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg μ))
  have hTime (t : ℝ) (ht : t ∈ I) : (∑ b, ∑ k, ‖time n t b k‖) ≤ 1/2 :=
    (hChart t ht).2.2.2.2.2.2.1
  have ht₀ : 0 ∈ I := ⟨neg_lt_zero.mpr (hρ.trans hρT),hρ.trans hρT⟩
  obtain ⟨he₀,hh₀⟩ := hInit ε n (u n 0) (time n 0)
    (fun j => by rw [h₀]; rfl) (hTime 0 ht₀) hRate₀
  have hDI : D ⊆ I := fun _ ht => abs_lt.mp ((abs_le.mpr ht).trans_lt hρT)
  refine ⟨hE,hH,hInc,he₀,hh₀,fun t ht => ⟨(hOrbit t (hDI ht)).1,hTime t (hDI ht)⟩,?_⟩
  intro r hr hrT hCap
  have hRI : Ioo (-r) r ⊆ I := fun _ ht => abs_lt.mp ((abs_lt.mpr ht).trans_le hrT)
  let cap := S ^ (1/100 : ℝ)
  have hcap : 0 ≤ cap*μ^2 :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hS) _) (sq_nonneg μ)
  have hLower (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      carrierReachedConfigurationHigh e 5 n (u n t) ≤ cap*μ^2 := by
    have hHigh := (hInc t (hRI ht)).trans (hCap t ht).2.le
    unfold carrierReachedConfigurationHigh
    apply (pi_norm_le_iff_of_nonneg hcap).mpr
    intro j
    apply (ENNReal.ofReal_le_ofReal_iff hcap).mp
    rw [ofReal_norm,enorm_cylinderCutRescaledWeight_eq_projected]
    exact (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
      ((carrierReachedConfigurationHigh_bounds ε 22 n (u n t) j).trans
        (ENNReal.ofReal_le_ofReal hHigh))
  have hZ (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      ‖configurationSources s n a (u n t)‖ₑ < δF := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hdR).mpr (hSmall n a (u n t) hA (hLower t ht)).1 |>.trans_le
      ((ENNReal.ofReal_toReal hdtop.ne).trans_le (min_le_left _ _))
  let rates (k : ReducedRate) : ModeDensity :=
    Fin.cases (G k.2) (fun i => phaseModeDerivative Q i (sourceDensity s (a k.2))) k.1
  have hRateRep (k : ReducedRate) :
      ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => rates k p.1 p.2 := by
    obtain ⟨b,j⟩ := k
    refine Fin.cases (motive := fun b =>
      ⇑(v₀ (b,j)) =ᵐ[phaseFrequencyMeasure] fun p => rates (b,j) p.1 p.2) (hv j) ?_ b
    intro i
    exact cylinder_ae_of_mode (measurable_cylinderL2Density (v₀ (i.succ,j)))
      (phaseModeDerivative_measurable Q i (sourceDensity_measurable s (a j))) (hMatch i j)
  have hRateEntrance (k : ReducedRate) :
      modeSourceNorm 1 1 (rates k) ≤ ENNReal.ofReal (max Binit B * μ) := by
    obtain ⟨b,j⟩ := k
    refine Fin.cases (motive := fun b =>
      modeSourceNorm 1 1 (rates (b,j)) ≤ ENNReal.ofReal (max Binit B * μ))
      ((hG₁ j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ))) ?_ b
    intro i
    have hLifted : modeSourceNorm 1 1 (phaseModeDerivative Q i (sourceDensity s (a j))) ≤
        ENNReal.ofReal (B*μ) :=
      (modeSourceNorm_order_mono (by decide : 1 ≤ 44) 1 _).trans (hLift i (true,j))
    exact hLifted.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ))
  have hLow' := hnLow hrT a (u n) v₀ rates ha hPa
    (fun j => (modeSourceNorm_order_mono (by decide : 8 ≤ 44) 1 _).trans (hFixed j))
    hRateRep hGslow hRateEntrance hMatch hEntry h₀ (fun t ht => by
      refine ⟨hFlow t (hRI ht),(hChart t (hRI ht)).1,(hOrbit t (hRI ht)).1,
        (fun i j => (hOrbit t (hRI ht)).2 j i),hLower t ht,?_⟩
      intro k
      refine (carrierRescaledNorm_scale_order_le he heε (by decide : 5 ≤ 22) _).trans
        ((enorm_carrierSymmetricEnergySq_controls_rate ε 22 n (time n t) (w n t)
          (hTime t (hRI ht)) k).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCap t ht).1.le (by norm_num))
  exact (hnSigned a (u n) z₀ v₀ gTail V G r hr hrT
    ha hMoment hPa hMa hFixed hBall hLift hMatch hEntry hV hG hz hv h₀ hgrad₀ hV₀ hG₂ hTail hRate₀
    (fun t ht => hFlow t (hRI ht)) (fun t ht => hChart t (hRI ht))
    (fun t ht => hOrbit t (hRI ht)) hZ
    (fun t ht => ⟨(hCap t ht).1.le,(hCap t ht).2.le⟩)
    (fun t ht => (hLow' t ht).2) (fun t ht => (hLow' t ht).1)).2.2

end QG.Scalar.Geometry.AuxiliaryPrice
