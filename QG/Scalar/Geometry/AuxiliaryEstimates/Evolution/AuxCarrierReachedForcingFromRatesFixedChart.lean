import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingProfile
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingRatesFixedChart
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
/-- The original nine-jet time rate and ten-jet energy forcing are
priced with the same cutoff state. The low time rate, undivided row
sizes, and scaled coefficient derivative bound are consequences of
the reached chart, entrance-tail estimates, and actual rate prices. -/
theorem exists_eventually_carrierReachedEnergyForcing_of_rates_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ δ Kjet Kc K : ℝ, ∃ Ka δF : ℝ≥0∞,
    0 < δ ∧ 0 ≤ Kjet ∧ 0 ≤ Kc ∧ 0 ≤ K ∧ Ka < ∞ ∧ 0 < δF ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ {μ Ecap : ℝ} {Hcap : ℝ≥0∞}, 0 < μ → μ ≤ 1 → 0 ≤ Ecap → Hcap < ∞ →
    Kjet*(ε^10)⁻¹*Ecap ≤ Q → ε⁻¹ ≤ Q →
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
    (∀ θ x, ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 →
    (2 : ℝ≥0∞)^9 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      ENNReal.ofReal (Kc*H) * (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) →
    ENNReal.ofReal H ≤ Hcap → E ≤ Ecap*μ →
    (∀ k, carrierRescaledNorm ε 5 (sourceDensity s (Z k)) ≤ ENNReal.ofReal H) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u (.inr k)))).re‖ ≤ G*Q*μ) →
    (∀ k, u (.inr (((2 : Axis).succ),k)) =
      cylinderCut n (g₀ k) + cylinderCutDerivative Q n 2 (u (.inl k))) →
    (∀ k θ x, ‖(evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a k))) θ x).re -
      (cylinderCutReadout n 0 θ x (g₀ k)).re‖ ≤ R) →
    (∀ k (i : Axis) θ x, ‖(evalMode 0 (phaseModeDerivative 0 i (sourceDensity s (Z k))) θ x).re‖ ≤ B) →
    ε*B*Q ≤ 1 → G*μ+B+R ≤ 1 →
    ∀ (I : Fin 10 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (T b k) (cylinderCut n (v k)))‖ ≤ K * (E+Q*μ*H) := by
  obtain ⟨δrate,Kjet,C,δrates,hδrate,hKjet,hC,hδrates,hRates⟩ := exists_eventually_carrierReached_forcingRates_le_fixed_chart P M s hG
  let C₀ := max 2 (max G C)
  have hC₀ : 0 ≤ C₀ := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hGC₀ : G ≤ C₀ := (le_max_left G C).trans (le_max_right _ _)
  have hCC₀ : C ≤ C₀ := (le_max_right G C).trans (le_max_right _ _)
  obtain ⟨δ₀,δ₁,Kc,K,Ka,hδ₀,hδ₁,hKc,hK,hKa,hForce⟩ :=
    exists_carrierReachedEnergyForcing_of_profile P M hs hC₀
  obtain ⟨δrow,hδrow,hRow⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M s
    (show (0 : ℝ) < 1/16 by norm_num)
  let δF := min δrates (min (ENNReal.ofReal δrow) (ENNReal.ofReal δ₀))
  have hδF : 0 < δF := lt_min hδrates (lt_min (ENNReal.ofReal_pos.mpr hδrow) (ENNReal.ofReal_pos.mpr hδ₀))
  refine ⟨min δrate δ₁,Kjet,Kc,K,Ka,δF,lt_min hδrate hδ₁,hKjet,hKc,hK,hKa,hδF,?_⟩
  intro ε hε hε₁ Q hQ μ Ecap Hcap hμ hμ₁ hEcap hHcap hPrice hInv
  have hRates := hRates hε hε₁ Q hQ hμ hμ₁ hEcap hHcap hPrice
  filter_upwards [hRates] with n hn
  intro a u g₀ j E H B R hE hH hB _hR Z z T A w v product F hu ha hP hM hZ hNear hRad hRadM
    hSymm hSmall hAbs hHcap' hEcap' hHigh hRate hLow hComp hTail hOrd hSpace hAngle I b
  have hZrow : ‖Z‖ < δrow := (ENNReal.ofReal_lt_ofReal_iff hδrow).mp (by
    rw [ofReal_norm]
    exact hZ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hZ₀ : ‖Z‖ < δ₀ := (ENNReal.ofReal_lt_ofReal_iff hδ₀).mp (by
    rw [ofReal_norm]
    exact hZ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hMass,hQuarter,hSmallA,_⟩ := hRow Z hZrow
  have hHalf : ‖cylinderMassSource M s Z‖ ≤ 1/2 := hMass.trans (by norm_num)
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hRates := hn a u hu ha hP (hZ.trans_le (min_le_left _ _)) hHalf
    (fun θ x => (hNear θ x).1.trans_le (min_le_left _ _)) hRad
    (fun k => (hHigh k).trans hHcap') (fun k => (hRate k).trans (ENNReal.ofReal_le_ofReal hEcap')) hLow
  let U := max (ε*B) ((G*μ+B+R)/Q)
  obtain ⟨hU,hEnv,hUPrice⟩ := carrierReached_envelopePrice_of_ordinary_gradient s n hs hε
    (zero_lt_one.trans_le hQ) a u g₀ hB hComp
    (fun k θ x => (hLow _ θ x).1) hTail hOrd
  have hRatePrice := mul_le_mul_of_nonneg_right hGC₀ hμ.le
  have hDerivPrice := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hQ₀) hμ.le
  exact hForce hε hε₁ n Q hQ a u j hμ.le hμ₁ hE hH (show 0 ≤ U from hU)
    hu ha hP hM hZ₀ (hHalf.trans_lt (by norm_num))
    (fun θ x => ⟨(hNear θ x).1.trans_le (min_le_right _ _),(hNear θ x).2⟩)
    hRad hRadM hSymm (fun b => (hQuarter b).trans (by norm_num))
    (fun i b k => (hSmallA i b k).trans (by norm_num)) hSmall hAbs
    ((hUPrice hInv hSpace hAngle).trans (le_max_left _ _)) hHigh hEnv hRate
    (fun k θ x => by
      rw [← cylinderCutReadout_apply]
      exact ((hLow k θ x).1).trans hRatePrice)
    (fun k θ x => (hRates.2 (k,j) θ x).trans hDerivPrice)
    (fun i k θ x => (hRates.1 i (k,j) θ x).trans hDerivPrice) I b

end QG.Scalar.Geometry.AuxiliaryPrice
