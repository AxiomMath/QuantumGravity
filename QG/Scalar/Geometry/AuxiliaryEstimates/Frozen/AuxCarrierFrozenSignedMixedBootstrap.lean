import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenMixedBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenSignedRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms

/-! The simultaneous signed estimates with the commuted energy forcing
supplied by the reached cutoff bootstrap. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
/-- Both signed bounds hold on the same projected orbit, with one set
of constants before the scale, cutoff, and signed interval. The
energy forcing and the physical derivative tail are supplied from
the bootstrap bounds and original gradient witness. -/
theorem exists_eventually_carrierReachedHigh_signed_integral_bounds_frozen_mixed {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B B₀ A D T CM L₀ γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hA : 1 ≤ A) (hT : 0 ≤ T) (hCM : 0 ≤ CM) (hL₀ : 0 ≤ L₀) (hD : 0 ≤ D)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ δ CE CH C : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 ≤ CE ∧ 0 ≤ CH ∧ 0 ≤ C ∧ 0 < δF ∧
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-γ)
    let εLow := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ {Fcap : ℝ≥0∞}, Fcap < ∞ →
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
    (∀ t ∈ Ioo (-r) r, ∀ θ x, ‖z t θ x‖ < δ) →
    (∀ t ∈ Ioo (-r) r, ‖Z t‖ₑ < δF) →
    (∀ t ∈ Ioo (-r) r, E t ≤ cap*μ ∧ H t ≤ cap*μ^2) →
    (∀ t ∈ Ioo (-r) r,
      (∀ k, carrierRescaledNorm εLow 5 (fun l ξ => cylinderCut n (u t (.inl k)) (l,ξ)) ≤ ENNReal.ofReal (cap*μ^2)) ∧
      (∀ k : ReducedRate, carrierRescaledNorm εLow 5
        (fun l ξ => cylinderCut n (w t k) (l,ξ)) ≤ ENNReal.ofReal ((2*cap)*μ))) →
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ Fcap) →
    (∀ t ∈ Ioo (-r) r, carrierReachedMeanRate n (u t) ≤ CM*(S^(γ/2)*μ^2)) →
    (∀ t ∈ Ioo (-r) r, ∀ k θ x,
      ‖(cylinderCutReadout n 0 θ x (w t k)).re‖ ≤ A*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (w t k))).re‖ ≤ A*Q*μ) →
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let p := D*(μ^2+μ*(2*E t+Hcut t))
      let N (v : CylinderL2) := carrierRescaledNorm ε 22 (fun l ξ => v (l,ξ))
      let V' (b : Index) := cylinderCut n (u t (.inr (b,j)))
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s (by omega : 0 < s) Q i
        (coefficientTail P s (Z t) (.inl (i,b)))
      let L (k l : ReducedRate) := accelerationToCylinder s
        (applyCoefficient P s (Z t) (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n (u t) k) (sourceRate s n (u t) l)))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      (∀ i b, N (cylinderConfigurationFlux P s n a (u t) j i b) ≤ ENNReal.ofReal p) ∧
      (∀ i b, N (cylinderConvolution (dC i b) (V' b)) ≤ ENNReal.ofReal p) ∧
      (∀ k l, N (L k l) ≤ ENNReal.ofReal p) ∧
      carrierDividedRescaledNorm ε Q 22
        (cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - cylinderCut n f) ≤ ENNReal.ofReal p) →
    ContinuousOn u (Ioo (-r) r) ∧ ContinuousOn E (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r,
      E t ≤ CE*μ + C*∫ x in Ι 0 t, ((1+Q*μ^2)*E x+Q*μ*H x) ∧
      H t ≤ CH*μ^2 + C*μ*∫ x in Ι 0 t, (E x+H x) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨δ₁,K,δF,hδ₁,hK,hδF,hBootstrap⟩ :=
    exists_eventually_carrierReachedHighEnergyForcing_frozen_of_mixed_bootstrap P M hs hγ hγ₁ hA₀ hB₀ hCM hL₀
  obtain ⟨δ₂,CE,CH,C,hδ₂,hCE,hCH,hC,hSigned⟩ :=
    exists_carrierReached_signed_integral_bounds_at_order_frozen_split (D := D) P M
      (m := 22) (by decide) hB hA hD
      (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hK) hT
  let δ := min δ₁ (min δ₂ 1)
  refine ⟨δ,CE,CH,C,δF,lt_min hδ₁ (lt_min hδ₂ zero_lt_one),hCE,hCH,hC,hδF,?_⟩
  filter_upwards [hBootstrap,eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hBoot hS hμ₁
  intro Q hSQ hQmax ε εLow μ cap Fcap hFcap
  have hS₀ := zero_lt_one.trans hS
  have hQ₀ := hS₀.le.trans hSQ
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by linarith)
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hBoot := hBoot Q hSQ hQmax hFcap
  filter_upwards [hBoot] with n hn
  intro a u z₀ v₀ gTail V G r hr hrT ha hMoment hPa hMa hFixed hBall hMatch hEntry hV hG hz hv h₀ hgrad₀
    hV₀ hG₀ hTailPrice hInitial Z z time w E Hcut H hFlow hChart hOrbit hzNear hZ hCap hLowCap hAcceleration hMean hLow hRows
  have hBμ : 0 ≤ B*μ^2 := mul_nonneg hB (sq_nonneg _)
  have hH₀ (t : ℝ) : 0 ≤ H t := add_nonneg hBμ (norm_nonneg _)
  have hE₀ (t : ℝ) : 0 ≤ 2*E t := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ₂' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδOne : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let g (i : Axis) (j : ReducedComponent) := v₀ (i.succ,j)
  have hShift (t θ : ℝ) (x : Space3) :
      reachedConfigurationReadout s n 0 θ x a (u t) = z t (θ - Q*x 2) x := by
    ext j
    change (evalMode 0 (sourceDensity s (Z t j)) θ x).re =
      (evalMode Q (sourceDensity s (Z t j)) (θ - Q*x 2) x).re
    rw [← evalMode_change_carrier Q 0 θ x (sourceDensity s (Z t j)),zero_mul,add_zero]
  have hPrices (t : ℝ) (ht : t ∈ Ioo (-r) r) :=
    let ⟨hReal,hP,hM,hRad,hRadM,_,hTime,hSymm⟩ := hChart t ht
    hn a (u t) g (hE₀ t) (hH₀ t) hReal ha hP hM (hZ t ht) hPa hMa hFixed hBall
      (fun θ x => by
        dsimp only
        rw [hShift]
        exact ⟨(hzNear t ht _ x).trans_le (min_le_left _ _),
          (hzNear t ht _ x).le.trans hδOne⟩)
      (fun θ x j => by simpa only [hShift] using hRad (θ - Q*x 2) x j)
      (fun θ x => by simpa only [hShift] using hRadM (θ - Q*x 2) x)
      (fun θ x => by simpa only [hShift] using hSymm (θ - Q*x 2) x)
      (hCap t ht).2
      ((mul_le_mul_of_nonneg_left (hCap t ht).1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
      (hLowCap t ht).1 (hLowCap t ht).2 (hAcceleration t ht)
      (le_add_of_nonneg_left hBμ)
      (enorm_carrierSymmetricEnergySq_controls_rate ε 22 n (time t) (w t) hTime)
      (hLow t ht) hMatch hEntry (fun i j => (hOrbit t ht).2 j i) (hMean t ht)
  have hTail (i : Axis) j θ x :
      ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
        (cylinderCutReadout n Q θ x (v₀ (i.succ,j))).re‖ ≤ A*μ := by
    rw [cylinderCutReadout_apply, ← evalMode_change_carrier 0 Q, ← evalMode_change_carrier 0 Q]
    have h := (hPrices 0 ⟨neg_lt_zero.mpr hr,hr⟩).1 i j (θ + Q*x 2 - 0*x 2) x
    rw [cylinderCutReadout_apply] at h
    refine h.trans ?_
    exact (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le :
      μ^2 ≤ μ).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hμ.le)
  apply hSigned (by omega : 0 < s) n hε hε₁ Q hQ₀ a u z₀ v₀ gTail V G μ r hμ.le hμ₁.le hr hrT
    ha hMoment hV hG hz hv h₀ hgrad₀ hV₀ hG₀ hTailPrice hInitial hFlow hChart hOrbit
    (fun t ht θ x => (hzNear t ht θ x).trans_le hδ₂') hTail
    (fun t ht k θ x => by
      rw [← cylinderCutReadout_apply]
      exact (hLow t ht k θ x).1)
    hRows
  intro t ht j I b
  refine ((hPrices t ht).2 j I b).trans ?_
  have hPrice : 0 ≤ Q*μ*H t := mul_nonneg (mul_nonneg hQ₀ hμ.le) (hH₀ t)
  have hExtra := mul_nonneg hK hPrice
  nlinarith only [hExtra]

end QG.Scalar.Geometry.AuxiliaryPrice
