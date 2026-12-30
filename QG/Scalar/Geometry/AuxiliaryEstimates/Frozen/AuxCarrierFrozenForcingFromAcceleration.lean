import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenForcingProfile
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenPointwiseRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedEnvelopePrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds

/-! Assemble the reached commuted forcing from the trajectory's rate
and configuration bounds, including the actual compression defects. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8500000 in
/-- The order-43 time rate and order-44 energy forcing are
priced with the same cutoff state. The low time rate, undivided row
sizes, and scaled coefficient derivative bound are consequences of
the reached chart, entrance-tail estimates, and actual rate prices. -/
theorem exists_eventually_carrierReachedHighEnergyForcing_frozen_of_acceleration {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s)
    {G L₀ : ℝ} (hG : 0 ≤ G) (hL₀ : 0 ≤ L₀) :
    ∃ δ Kjet Kc K : ℝ, ∃ Ka δF δ₀ : ℝ≥0∞,
    0 < δ ∧ 0 ≤ Kjet ∧ 0 ≤ Kc ∧ 0 ≤ K ∧ Ka < ∞ ∧ 0 < δF ∧ 0 < δ₀ ∧
    ∀ {ε εLow : ℝ}, 0 < ε → ε ≤ 1 → 0 < εLow → εLow ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {μ Ecap : ℝ} {Fcap : ℝ≥0∞}, 0 < μ → μ ≤ 1 → 0 ≤ Ecap → Fcap < ∞ →
    Kjet*(εLow^10)⁻¹*Ecap ≤ Q → ε⁻¹ ≤ Q →
    ENNReal.ofReal (L₀*μ^2) ≤ δ₀ → 2^43*(Kc*L₀*μ^2) ≤ 1/32 →
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : ReducedComponent → CylinderL2) (j : ReducedComponent)
      {E H B R : ℝ}, 0 ≤ E → 0 ≤ H → 0 ≤ B → 0 ≤ R →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    let T := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let product (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • product k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (product k l)))
    u.FourierReal → (∀ k, ModeConjugateSymmetric (sourceDensity s (a k))) →
    P.Fits s Z → M.Fits s Z → ‖Z‖ₑ < δF →
    P.Fits s a → M.Fits s a →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L₀*μ^2)) →
    (∀ θ x, let y j := (evalMode 0 (sourceDensity s (a j)) θ x).re
      (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 →
    (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      ENNReal.ofReal (Kc*H) * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/32) →
    (∀ j, let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ Fcap) →
    (∀ k : ReducedRate, carrierRescaledNorm εLow 5
      (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ ENNReal.ofReal (Ecap*μ)) →
    carrierReachedConfigurationHigh ε 22 n u ≤ H →
    (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u (.inr k)))).re‖ ≤ G*Q*μ) →
    (∀ k, u (.inr (((2 : Axis).succ),k)) =
      cylinderCut n (g₀ k) + cylinderCutDerivative Q n 2 (u (.inl k))) →
    (∀ k θ x, ‖(evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a k))) θ x).re -
      (cylinderCutReadout n 0 θ x (g₀ k)).re‖ ≤ R) →
    (∀ k (i : Axis) θ x, ‖(evalMode 0 (phaseModeDerivative 0 i (sourceDensity s (Z k))) θ x).re‖ ≤ B) →
    ε*B*Q ≤ 1 → G*μ+B+R ≤ 1 →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (T b k) (cylinderCut n (v k)))‖ ≤ K * ((1+Q*μ^2)*E+Q*μ*H) := by
  obtain ⟨δrate,Kjet,C,hδrate,hKjet,hC,hRates⟩ := exists_eventually_carrierReached_forcingRates_le_of_acceleration P M s hG
  let C₀ := max 2 (max G C)
  have hC₀ : 0 ≤ C₀ := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hGC₀ : G ≤ C₀ := (le_max_left G C).trans (le_max_right _ _)
  have hCC₀ : C ≤ C₀ := (le_max_right G C).trans (le_max_right _ _)
  obtain ⟨δ₁,Kc,K,Ka,δ₀,hδ₀,hδ₁,hKc,hK,hKa,hForce⟩ :=
    exists_carrierReachedEnergyForcing_atFortyFour_of_frozen_profile P M hs hC₀ hL₀
  obtain ⟨δrow,hδrow,hRow⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/16 by norm_num)
  let δF := min (ENNReal.ofReal δrow) δ₀
  have hδF : 0 < δF := lt_min (ENNReal.ofReal_pos.mpr hδrow) hδ₀
  refine ⟨min δrate δ₁,Kjet,Kc,K,Ka,δF,δ₀,lt_min hδrate hδ₁,hKjet,hKc,hK,hKa,hδF,hδ₀,?_⟩
  intro ε εLow hε hε₁ hεLow hεLow₁ Q hQ μ Ecap Hcap hμ hμ₁ hEcap hFcap hPrice hInv hEntranceSmall hFrozen
  have hRates := hRates hεLow hεLow₁ Q hQ hμ hμ₁ hEcap hFcap hPrice
  filter_upwards [hRates] with n hn
  intro a u g₀ j E H B R hE hH hB _hR Z z T A w v product F hu ha hP hM hZ hPa hMa hFixed hBall hNear hRad hRadM
    hSymm hSmall hAbs hHighLow hRateLow hHigh hRate hLow hComp hTail hOrd hSpace hAngle I b
  have hZrow : ‖Z‖ < δrow := (ENNReal.ofReal_lt_ofReal_iff hδrow).mp (by
    rw [ofReal_norm]
    exact hZ.trans_le (min_le_left _ _))
  have hZ₀ (k : ReducedComponent) : modeSourceNorm 0 1 (sourceDensity s (Z k)) ≤ δ₀ := by
    apply (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans
    rw [modeSourceNorm_sourceDensity]
    have hComponent : ‖Z k‖ₑ ≤ ‖Z‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm Z k)
    exact hComponent.trans
      (hZ.le.trans (min_le_right _ _))
  obtain ⟨hMass,hQuarter,hSmallA,_⟩ := hRow Z hZrow
  have hHalf : ‖cylinderMassSource M s Z‖ ≤ 1/2 := hMass.trans (by norm_num)
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hRates := hn a u hu ha hP hHalf
    (fun θ x => (hNear θ x).1.trans_le (min_le_left _ _)) hRad
    hHighLow hRateLow hLow
  let U := max (ε*B) ((G*μ+B+R)/Q)
  obtain ⟨hU,hEnv,hUPrice⟩ := carrierReached_envelopePrice_of_ordinary_gradient s n hs hε
    (zero_lt_one.trans_le hQ) a u g₀ hB hComp
    (fun k θ x => (hLow _ θ x).1) hTail hOrd
  have hRatePrice := mul_le_mul_of_nonneg_right hGC₀ hμ.le
  have hDerivPrice := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hQ₀) hμ.le
  exact hForce hε hε₁ n Q hQ hInv a u j hμ.le hμ₁ hE hH (show 0 ≤ U from hU)
    hu ha hP hM hPa hMa (hHalf.trans_lt (by norm_num)) hZ₀ hEntranceSmall hFixed hBall
    (fun θ x => ⟨(hNear θ x).1.trans_le (min_le_right _ _),(hNear θ x).2⟩)
    hRad hRadM hSymm (fun b => (hQuarter b).trans (by norm_num))
    (fun i b k => (hSmallA i b k).trans (by norm_num)) hSmall hFrozen hAbs
    ((hUPrice hInv hSpace hAngle).trans (le_max_left _ _)) hHigh hEnv hRate
    (fun k θ x => by
      rw [← cylinderCutReadout_apply]
      exact ((hLow k θ x).1).trans hRatePrice)
    (fun k θ x => (hRates.2 (k,j) θ x).trans hDerivPrice)
    (fun i k θ x => (hRates.1 i (k,j) θ x).trans hDerivPrice) I b

end QG.Scalar.Geometry.AuxiliaryPrice
