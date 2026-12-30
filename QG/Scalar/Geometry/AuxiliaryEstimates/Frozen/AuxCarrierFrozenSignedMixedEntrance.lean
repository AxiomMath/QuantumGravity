import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenSignedMixedBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenDividedOrdinary
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerCaps
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenDuhamelProfile
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenChartProfiles
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCompressionBootstrap

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
/-- Both signed bounds hold on the same projected orbit, with one set
of constants before the scale, cutoff, and signed interval. All forcing
rows are supplied by the frozen Fourier entrance and the same reached
state under the stated low and high caps. -/
theorem exists_eventually_carrierReachedHigh_signed_integral_bounds_of_newton_split {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B B₀ G₀ T CM L₀ γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG₀ : 0 ≤ G₀) (hT : 0 ≤ T) (hCM : 0 ≤ CM) (hL₀ : 0 ≤ L₀)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ CE CH C : ℝ, ∃ δF : ℝ≥0∞, 0 ≤ CE ∧ 0 ≤ CH ∧ 0 ≤ C ∧ 0 < δF ∧
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-γ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (gTail : Axis → ReducedComponent → CylinderL2)
    (V G : ReducedComponent → ModeDensity) (r : ℝ), 0 < r → r ≤ T →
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
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) + cylinderCut n (gTail i j)) →
    (∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2))) →
    (∀ i j, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (gTail i j) (l,ξ)) ≤
      ENNReal.ofReal (B * μ^2)) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u 0 (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal (B*μ)) →
    let Z t := configurationSources s n a (u t)
    let z t θ x := reachedConfigurationReadout s n Q θ x a (u t)
    let time t := cylinderUndividedTimeTail P M s (Z t)
    let w (t : ℝ) (k : ReducedRate) := u t (.inr k)
    let E t := Real.sqrt (carrierSymmetricEnergySq ε 22 n (time t) (w t))
    let Hcut t := carrierReachedConfigurationHigh ε 22 n (u t)
    let H t := B*μ^2 + Hcut t
    (∀ t ∈ Ioo (-r) r, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t) →
    (∀ t ∈ Ioo (-r) r, (u t).FourierReal ∧ P.Fits s (Z t) ∧ M.Fits s (Z t) ∧
      (∀ θ x k, z t θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      (∀ θ x, z t θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) ∧
      ‖cylinderMassSource M s (Z t)‖ < 1 ∧
      (∑ b, ∑ k, ‖time t b k‖) ≤ 1/2 ∧
      (∀ θ x, (reducedInverse (z t θ x)).IsSymm)) →
    (∀ t ∈ Ioo (-r) r, (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j)))) →
    (∀ t ∈ Ioo (-r) r, ‖Z t‖ₑ < δF) →
    (∀ t ∈ Ioo (-r) r, E t ≤ cap*μ ∧ H t ≤ cap*μ^2) →
    (∀ t ∈ Ioo (-r) r, carrierReachedMeanRate n (u t) ≤ CM*(S^(γ/2)*μ^2)) →
    (∀ t ∈ Ioo (-r) r, ∀ k θ x,
      ‖(cylinderCutReadout n 0 θ x (w t k)).re‖ ≤ G₀*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (w t k))).re‖ ≤ G₀*Q*μ) →
    ContinuousOn u (Ioo (-r) r) ∧ ContinuousOn E (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r,
      E t ≤ CE*μ + C*∫ x in Ι 0 t, ((1+Q*μ^2)*E x+Q*μ*H x) ∧
      H t ≤ CH*μ^2 + C*μ*∫ x in Ι 0 t, (E x+H x) := by
  obtain ⟨A,hA,hAB,hAG,hAL,hProfile⟩ :=
    exists_eventually_carrierReached_frozen_duhamel_profiles hγ hγ₁ hB hB₀ hG₀ hL₀ hs
  obtain ⟨δD,D,F,δDF,hδD,hD,hAF,hδDF,hDuhamel⟩ :=
    exists_carrierReached_duhamel_fortyFour_split_rows P hA
  obtain ⟨J,hJ,hCompression⟩ :=
    exists_eventually_carrierReached_compression_fortyFour_of_energy_cap P M hs hγ hγ₁ hB hB₀ hG₀ hD
  obtain ⟨Ja,hJa,hAccel⟩ := exists_carrierReached_dividedAcceleration_le_of_split_rows P hD
  obtain ⟨δS,CE,CH,C,δF,hδS,hCE,hCH,hC,hδF,hSigned⟩ :=
    exists_eventually_carrierReachedHigh_signed_integral_bounds_frozen_mixed
      P M hγ hγ₁ hB hB₀ hA hT hCM hL₀ (add_nonneg hD hJ) hs
  let δ := min δD δS
  have hδ : 0 < δ := lt_min hδD hδS
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hFitLim (U : ℝ) :
      Tendsto (fun S : ℝ => ENNReal.ofReal (U*weakScale S)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (weakScale_tendsto_zero.const_mul U)
  let W : ℝ≥0∞ := (6*(‖(auxFourierNormalization : ℂ)‖ₑ*ENNReal.ofReal ((4 : ℝ)^22))) *
    (Fintype.card ReducedComponent : ℝ≥0∞)
  have hW : W < ∞ := by
    dsimp only [W]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top))
      (ENNReal.natCast_lt_top _)
  have hFitAll : ∀ᶠ S : ℝ in atTop, ∀ q : ReducedCoefficient,
      W*ENNReal.ofReal (F*weakScale S) < (P.inner q : ℝ≥0∞) := by
    have hlim := (ENNReal.continuous_const_mul hW.ne).continuousAt.tendsto.comp (hFitLim F)
    rw [mul_zero] at hlim
    exact eventually_all.mpr fun q => hlim.eventually_lt_const (by exact_mod_cast P.inner_pos q)
  refine ⟨CE,CH,C,δF,hCE,hCH,hC,hδF,?_⟩
  filter_upwards [hProfile δ δDF hδ hδDF,hCompression,hSigned,
    eventually_gt_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    (hFitLim A).eventually_lt_const hδDF,hFitAll] with S hProf hComp hSgn hS hμ₁ hAFit hFit
  intro Q hSQ hQmax ε μ cap
  let εLow : ℝ := S ^ (-1/2000 : ℝ)
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by linarith)
  have hμ : 0 ≤ μ := weakScale_nonneg hS.le
  have hQ : 0 ≤ Q := hS₀.le.trans hSQ
  let Gcap := ENNReal.ofReal ((ε^8)⁻¹) * (ENNReal.ofReal (1+ε⁻¹+|Q|) *
    ENNReal.ofReal (Ja*(μ+2*(cap*μ)+cap*μ^2)))
  have hGcap : Gcap < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  filter_upwards [hProf Q,hComp Q hSQ hQmax,hSgn Q hSQ hQmax hGcap] with n hnP hnC hnS
  intro a u z₀ v₀ gTail V G r hr hrT ha hMoment hPa hMa hFixed hBall hLift hMatch hEntry hV hG hz hv
    h₀ hgrad₀ hV₀ hG₀ hTailPrice hInitial Z z time w E Hcut H hFlow hChart hOrbit hZ hCap hMean hLow
  let g (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hAentry i j : carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (g i j) (l,ξ)) ≤
      ENNReal.ofReal (B*μ) := by
    simpa only [g,h₀,Sum.elim_inr,cylinderCut_idem] using hInitial (i.succ,j)
  have hεLow : 0 ≤ εLow := Real.rpow_nonneg hS₀.le _
  have hεLowHigh : εLow ≤ ε := Real.rpow_le_rpow_of_exponent_le hS.le (by linarith only [hγ₁])
  have hAchart (θ : ℝ) (x : Space3) :
      (∀ k, (fun j => (evalMode Q (sourceDensity s (a j)) θ x).re) ∈
        eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      (fun j => (evalMode Q (sourceDensity s (a j)) θ x).re) ∈
        eball (0 : ReducedComponent → ℝ) M.radius := by
    simpa only [← evalMode_change_carrier 0 Q θ x,zero_mul,sub_zero] using hBall (θ+Q*x 2) x
  have hRcap (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      2*E t ≤ 2*(cap*μ) ∧ Hcut t ≤ cap*μ^2 :=
    ⟨mul_le_mul_of_nonneg_left (hCap t ht).1 (by norm_num),
      (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg μ))).trans (hCap t ht).2⟩
  have hRnorm (t : ℝ) (ht : t ∈ Ioo (-r) r) :=
    enorm_carrierSymmetricEnergySq_controls_rate ε 22 n (time t) (w t) (hChart t ht).2.2.2.2.2.2.1
  have hLowCap (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      (∀ k, carrierRescaledNorm εLow 5 (fun l ξ => cylinderCut n (u t (.inl k)) (l,ξ)) ≤
        ENNReal.ofReal (cap*μ^2)) ∧
      (∀ k : ReducedRate, carrierRescaledNorm εLow 5
        (fun l ξ => cylinderCut n (w t k) (l,ξ)) ≤ ENNReal.ofReal ((2*cap)*μ)) := by
    constructor
    · intro k
      have hh := carrierReachedConfigurationHigh_bounds ε 22 n (u t) k
      exact (carrierRescaledNorm_scale_order_le hεLow hεLowHigh (by decide : 5 ≤ 22) _).trans
        (hh.trans (ENNReal.ofReal_le_ofReal (hRcap t ht).2))
    · intro k
      refine (carrierRescaledNorm_scale_order_le hεLow hεLowHigh (by decide : 5 ≤ 22) _).trans
        ((hRnorm t ht k).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_assoc]
      exact (hRcap t ht).1
  have hProfiles (t : ℝ) (ht : t ∈ Ioo (-r) r) :=
    hnP a (u t) g (hRcap t ht).2 (hOrbit t ht).1 hMatch (fun i j => (hOrbit t ht).2 j i) hEntry hAentry
      (fun k => (hRnorm t ht k).trans (ENNReal.ofReal_le_ofReal (hRcap t ht).1))
      hFixed hLift (fun k θ x => (hLow t ht k θ x).1)
  have hSize (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      0 ≤ 2*E t := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hs₀ : 0 < s := by omega
  have hDuhamelRows (t : ℝ) (ht : t ∈ Ioo (-r) r) :=
    hDuhamel hε hε₁ hs₀ n Q a (u t) g hμ hμ₁.le (hSize t ht)
      hPa (hChart t ht).2.1 (hChart t ht).1 ha
      (fun θ x => ⟨(hAchart θ x).1, ((hProfiles t ht).1 θ x).1.trans_le (min_le_left _ _),((hProfiles t ht).1 θ x).2⟩)
      (fun θ x => ⟨(hChart t ht).2.2.2.1 θ x, ((hProfiles t ht).2.1 θ x).1.trans_le (min_le_left _ _),((hProfiles t ht).2.1 θ x).2⟩)
      (hProfiles t ht).2.2.1 (hProfiles t ht).2.2.2.1
      (fun j => (hFixed j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAL (sq_nonneg μ))))
      (fun j => ((hProfiles t ht).2.2.2.2.1 j).trans (ENNReal.ofReal_le_ofReal (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hμ)))
      (fun q => by simpa only [W,mul_assoc] using (hFit q).le)
      hAFit.le
      (fun i k => (hLift i k).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB hμ)))
      (hProfiles t ht).2.2.2.2.2 hMatch (fun i j => (hOrbit t ht).2 j i) (hOrbit t ht).1
      (fun i j => (hAentry i j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB hμ)))
      (hRnorm t ht)
      (fun k θ x => ((hLow t ht k θ x).1).trans (mul_le_mul_of_nonneg_right hAG hμ))
  have hAcceleration (t : ℝ) (ht : t ∈ Ioo (-r) r) (j : ReducedComponent) :
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ Gcap := by
    intro f
    have hDuh := hDuhamelRows t ht j
    have hf := hAccel hs₀ n ε Q 22 a (u t) j hμ hμ₁.le (hSize t ht) (norm_nonneg _)
      (fun b => hRnorm t ht (b,j)) hDuh.1 hDuh.2.1 hDuh.2.2
    refine (eLpNorm_cylinderWeightedMode_le_divided hε hε₁ Q (by decide : 4+1 ≤ 22) f).trans ?_
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (hf.trans (ENNReal.ofReal_le_ofReal ?_)))
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hRcap t ht).1) (hRcap t ht).2) hJa
  refine hnS a u z₀ v₀ gTail V G r hr hrT ha hMoment hPa hMa hFixed hBall hMatch hEntry hV hG hz hv
    h₀ hgrad₀ hV₀ hG₀ hTailPrice hInitial hFlow hChart hOrbit
    (fun t ht θ x => (((hProfiles t ht).2.1 θ x).1).trans_le (min_le_right _ _))
    hZ hCap hLowCap hAcceleration hMean
    (fun t ht k θ x => ⟨((hLow t ht k θ x).1).trans (mul_le_mul_of_nonneg_right hAG hμ),
      ((hLow t ht k θ x).2).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hAG (mul_nonneg hQ hμ))
      ⟩) ?_
  intro t ht j
  obtain ⟨hReal,hP,hM,hBallP,hBallM,hMass,_,_⟩ := hChart t ht
  have hDuh := hDuhamelRows t ht
  have hDef := hnC a (u t) g (hSize t ht) (hRcap t ht).1 (hRcap t ht).2
    hReal ha hP hM hMa hMass
    (fun θ x => ⟨hBallP θ x,hBallM θ x,((hProfiles t ht).2.1 θ x).2⟩)
    (fun θ x => (hAchart θ x).2) (hOrbit t ht).1 hMatch (fun i j => (hOrbit t ht).2 j i)
    hEntry hLift hAentry (hRnorm t ht) (fun k θ x => (hLow t ht k θ x).1) hDuh j
  have hCost : 0 ≤ μ^2+μ*(2*E t+Hcut t) := by
    exact add_nonneg (sq_nonneg μ) (mul_nonneg hμ (add_nonneg (hSize t ht) (norm_nonneg _)))
  have hDle := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ : D ≤ D+J) hCost)
  have hJle := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD : J ≤ D+J) hCost)
  exact ⟨fun i b => ((hDuh j).1 i b).trans hDle,fun i b => ((hDuh j).2.1 i b).trans hDle,
    fun k l => ((hDuh j).2.2 k l).trans hDle,hDef.trans hJle⟩

end QG.Scalar.Geometry.AuxiliaryPrice
