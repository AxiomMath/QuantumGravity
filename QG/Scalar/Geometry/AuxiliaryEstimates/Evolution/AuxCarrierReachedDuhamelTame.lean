import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelBudget

/-! The actual high signed estimate from the tame coefficient and rate
prices and the shifted compression estimate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 2000000 in
/-- The high Duhamel bound with primitive cut rate and coefficient prices
on the actual orbit. Its constants use the fixed order, time horizon and
prices of the entrance and multiplier bounds. -/
theorem carrierReachedConfigurationHigh_signed_le_of_tame_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {m : ℕ} (hm₀ : 3 ≤ m) (hm : m ≤ 22)
    {B A D T : ℝ} (hB : 0 ≤ B) (hA : 1 ≤ A) (hT : 0 ≤ T) :
    ∃ CH C : ℝ, 0 ≤ CH ∧ 0 ≤ C ∧
    ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    (V G : ReducedComponent → ModeDensity)
    (_hV : ∀ j l, Measurable (V j l)) (_hG : ∀ j l, Measurable (G j l))
    (_hz : ∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2)
    (_hv : ∀ j, ⇑(v₀ (0,j)) =ᵐ[phaseFrequencyMeasure] fun p => G j p.1 p.2)
    (_h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)))
    (_hgrad₀ : ∀ j (i : Axis),
      cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)))
    {μ r : ℝ} (_hμ : 0 ≤ μ) (_hμ₁ : μ ≤ 1) (_hr : 0 < r) (_hrT : r ≤ T)
    (_hV₀ : ∀ j, modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B * μ^2))
    (_hG₀ : ∀ j, CarrierSlowBound Q 2 (G j) (ENNReal.ofReal (B * μ^2)))
    (_hOrbit : ∀ t ∈ Ioo (-r) r,
      HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t ∧
      P.Fits s (configurationSources s n a (u t)) ∧ M.Fits s (configurationSources s n a (u t)) ∧
      ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1 ∧
      (∀ k, cylinderCut n (u t k) = u t k) ∧
      (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u t (.inl j))))
    (E : ℝ → ℝ) (_hE : ContinuousOn E (Ioo (-r) r)) (_hE₀ : ∀ t ∈ Ioo (-r) r, 0 ≤ E t),
    let H t := carrierReachedConfigurationHigh ε m n (u t)
    let p t := μ^2 + μ * (E t + H t)
    (∀ t ∈ Ioo (-r) r,
      let Z := configurationSources s n a (u t)
      let C k := normalizedCylinderCoefficient s (coefficientTail P s Z k)
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s Z (.inl (i,b)))
      let v (k : ReducedRate) := cylinderCut n (u t (.inr k))
      let X := μ + E t + H t
      (∀ k, ModeConjugateSymmetric (carrierCutJetDensity n (u t (.inr k))) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => v k (l,ξ)) θ x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => v k (l,ξ)) ≤ ENNReal.ofReal (E t)) ∧
      (∀ k, ModeConjugateSymmetric (fun l ξ => C k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => C k (l,ξ)) θ x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => C k (l,ξ)) ≤ ENNReal.ofReal (A*X)) ∧
      (∀ i b, ModeConjugateSymmetric (fun l ξ => dC i b (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => dC i b (l,ξ)) θ x).re‖ ≤ A * μ) ∧
        carrierRescaledNorm ε m (fun l ξ => dC i b (l,ξ)) ≤ ENNReal.ofReal (A*X))) →
    (∀ t ∈ Ioo (-r) r, ∀ j,
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
      carrierDividedRescaledNorm ε Q m
        (cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - cylinderCut n f) ≤
          ENNReal.ofReal (D * p t)) →
    ∀ t ∈ Ioo (-r) r, H t ≤ CH * μ^2 + C * μ * ∫ x in Ι 0 t, (E x + H x) := by
  obtain ⟨K,J,hK,_,hRows⟩ := exists_carrierReachedDuhamel_products_le P m hm₀ hA
  let R := max K D
  let C := (Fintype.card Axis : ℝ) * Fintype.card Index
  let L := C + (Fintype.card ReducedRate : ℝ)^2 + 1
  let B₁ := (C + (1+T)*L) * R
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := hK.trans (le_max_left _ _)
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  refine ⟨(3+T)*B+B₁*T,B₁,by positivity,hB₁,?_⟩
  intro s hs n ε hε hε₁ Q a u z₀ v₀ V G hV hG hz hv h₀ hgrad₀ μ r hμ hμ₁ hr hrT
    hV₀ hG₀ hOrbit E hE hE₀ H p hTame hDef
  apply carrierReachedConfigurationHigh_signed_le_of_row_prices P M hs n
    (by rwa [abs_of_pos hε]) hm Q a u z₀ v₀ V G hV hG hz hv h₀ hgrad₀ hμ hB hR hT hr hrT hV₀ hG₀
    hOrbit E hE hE₀
  intro t ht j
  obtain ⟨hRate,hCoef,hGrad⟩ := hTame t ht
  obtain ⟨hFlux,hDeriv,hQuad,_⟩ := hRows hs n hε hε₁ Q a (u t) hμ hμ₁ (hE₀ t ht)
    (show 0 ≤ H t from norm_nonneg _) hRate hCoef hGrad j
  have hp₀ : 0 ≤ p t := add_nonneg (sq_nonneg _) (mul_nonneg hμ (add_nonneg (hE₀ t ht) (norm_nonneg _)))
  have hOrd : ENNReal.ofReal (K * (μ*(μ+E t+H t))) ≤ ENNReal.ofReal (R * p t) := by
    rw [show μ*(μ+E t+H t) = p t by dsimp [p]; ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hp₀)
  exact ⟨fun i b => (hFlux i b).trans hOrd,fun i b => (hDeriv i b).trans hOrd,
    fun k l => (hQuad k l).trans hOrd,(hDef t ht j).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hp₀))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
