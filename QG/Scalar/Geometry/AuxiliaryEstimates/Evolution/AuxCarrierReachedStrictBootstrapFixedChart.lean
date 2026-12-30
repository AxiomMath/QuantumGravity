import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSignedBootstrapFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierStrictEnergyBudget

/-! Strict improvement of the original high caps on the same signed cutoff orbit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem exists_eventually_carrierReached_strict_of_bootstrap_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B B₀ A D T CM : ℝ}
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hA : 1 ≤ A) (hT : 0 ≤ T) (hCM : 0 ≤ CM)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ δ : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 < δF ∧
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (V G : ReducedComponent → ModeDensity) (r : ℝ), 0 < r → r ≤ T →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ j l, Measurable (V j l)) → (∀ j l, Measurable (G j l)) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
    (∀ j, ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p => G j p.1 p.2) →
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) →
    (∀ j (i : Axis), cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    (∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2)) →
    (∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2))) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u 0 (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal (B*μ)) →
    let Z t := configurationSources s n a (u t)
    let z t θ x := reachedConfigurationReadout s n Q θ x a (u t)
    let time t := cylinderUndividedTimeTail P M s (Z t)
    let w (t : ℝ) (k : ReducedRate) := u t (.inr k)
    let E t := Real.sqrt (carrierSymmetricEnergySq ε 5 n (time t) (w t))
    let Hcut t := carrierReachedConfigurationHigh ε 5 n (u t)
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
    (∀ t ∈ Ioo (-r) r, carrierReachedMeanRate n (u t) ≤ CM*(S^(1/4000 : ℝ)*μ^2)) →
    (∀ t ∈ Ioo (-r) r, ∀ k θ x,
      ‖(cylinderCutReadout n 0 θ x (w t k)).re‖ ≤ A*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (w t k))).re‖ ≤ A*Q*μ) →
    (∀ t ∈ Ioo (-r) r,
      let X := μ + 2*E t + Hcut t
      let C k := normalizedCylinderCoefficient s (coefficientTail P s (Z t) k)
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s (by omega) Q i
        (coefficientTail P s (Z t) (.inl (i,b)))
      (∀ k, ModeConjugateSymmetric (fun l ξ => C k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => C k (l,ξ)) θ x).re‖ ≤ A*μ) ∧
        carrierRescaledNorm ε 5 (fun l ξ => C k (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
      (∀ i b, ModeConjugateSymmetric (fun l ξ => dC i b (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => dC i b (l,ξ)) θ x).re‖ ≤ A*μ) ∧
        carrierRescaledNorm ε 5 (fun l ξ => dC i b (l,ξ)) ≤ ENNReal.ofReal (A*X))) →
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      carrierDividedRescaledNorm ε Q 5
        (cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (D*(μ^2+μ*(2*E t+Hcut t)))) →
    ∀ t ∈ Ioo (-r) r, E t < cap*μ/2 ∧ H t < cap*μ^2/2 := by
  obtain ⟨δ,CE,CH,C,δF,hδ,hCE,hCH,hC,hδF,hSigned⟩ :=
    exists_eventually_carrierReached_signed_integral_bounds_of_bootstrap_fixed_chart
      (D := D) P M hB hB₀ hA hT hCM hs
  have hb : (0 : ℝ) < 1/200 := by norm_num
  refine ⟨δ,δF,hδ,hδF,?_⟩
  filter_upwards [hSigned,eventually_carrierSignedEnergy_strict_bootstrap hC hCE hCH hT hb,
    (tendsto_rpow_atTop hb).eventually_ge_atTop (2 : ℝ),
    eventually_gt_atTop (1 : ℝ)] with S hSigned hStrict hTwo hS
  intro Q hSQ hQmax ε μ cap
  have hS₀ := zero_lt_one.trans hS
  have hQ₀ := hS₀.le.trans hSQ
  have hμ₀ := weakScale_nonneg hS.le
  have hPower : 2*S^(1/200 : ℝ) ≤ cap := by
    calc
      _ ≤ S^(1/200 : ℝ)*S^(1/200 : ℝ) :=
        mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hS₀.le _)
      _ = cap := by
        rw [← Real.rpow_add hS₀]
        congr 1
        norm_num
  have hSigned := hSigned Q hSQ hQmax
  filter_upwards [hSigned] with n hn
  intro a u z₀ v₀ V G r hr hrT ha hMoment hHighInitial hMatch hEntry hV hG hz hv h₀ hgrad₀
    hV₀ hG₀ hInitial Z z time w E Hcut H hFlow hChart hOrbit hzNear hZ hCap hMean hLow hCoef hDef
  obtain ⟨hu,hE,hBounds⟩ := hn a u z₀ v₀ V G r hr hrT ha hMoment hHighInitial hMatch hEntry
    hV hG hz hv h₀ hgrad₀ hV₀ hG₀ hInitial hFlow hChart hOrbit hzNear hZ hCap hMean hLow hCoef hDef
  have hH : ContinuousOn H (Ioo (-r) r) :=
    continuousOn_const.add ((continuous_carrierReachedConfigurationHigh ε 5 n).comp_continuousOn hu)
  have hNonneg (t : ℝ) (_ : t ∈ Ioo (-r) r) : 0 ≤ E t ∧ 0 ≤ H t :=
    ⟨Real.sqrt_nonneg _, add_nonneg (mul_nonneg hB (sq_nonneg _)) (norm_nonneg _)⟩
  have hClose := hStrict Q hQ₀ hQmax hrT E H hE hH hNonneg
    (fun t ht => (hBounds t ht).1) (fun t ht => (hBounds t ht).2)
  intro t ht
  obtain ⟨hEt,hHt⟩ := hClose t ht
  exact ⟨hEt.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hPower hμ₀]),
    hHt.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hPower (sq_nonneg μ)])⟩

end QG.Scalar.Geometry.AuxiliaryPrice
