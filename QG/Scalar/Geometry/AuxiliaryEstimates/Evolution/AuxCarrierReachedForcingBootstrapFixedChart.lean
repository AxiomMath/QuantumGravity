import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingFromRatesFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedForcingScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedAbsorption

/-! The commuted forcing price at the manuscript scales, with one
threshold in the design scale and one threshold in the Galerkin cutoff. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

set_option maxRecDepth 6500 in
set_option maxHeartbeats 12500000 in
/-- The reached energy forcing follows from the order-ten bootstrap
caps, the small real chart, the low rates and the phase mean price.
The ordinary gradient, row sizes, time rate and absorption price are
supplied by the same cutoff orbit and original entrance. -/
theorem exists_eventually_carrierReachedEnergyForcing_of_bootstrap_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {G B₀ CM : ℝ} (hG : 0 ≤ G) (hB₀ : 0 ≤ B₀) (hCM : 0 ≤ CM) :
    ∃ δ K : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 ≤ K ∧ 0 < δF ∧
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2)
      {E H : ℝ}, 0 ≤ E → 0 ≤ H →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    let T := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    u.FourierReal → (∀ k, ModeConjugateSymmetric (sourceDensity s (a k))) →
    P.Fits s Z → M.Fits s Z → ‖Z‖ₑ < δF →
    (∀ θ x, ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    H ≤ cap*μ^2 → E ≤ (2*cap)*μ →
    (∀ k, carrierRescaledNorm ε 5 (sourceDensity s (Z k)) ≤ ENNReal.ofReal H) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u (.inr k)))).re‖ ≤ G*Q*μ) →
    (∀ b k l, (fun ξ => g₀ b k (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a k)) l) →
    (∀ b k, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ b k, u (.inr (b.succ,k)) = cylinderCut n (g₀ b k) + cylinderCutDerivative Q n b (u (.inl k))) →
    carrierReachedMeanRate n u ≤ CM*(S^(1/4000 : ℝ)*μ^2) →
    (∀ i j θ x, ‖(evalMode 0 (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n 0 θ x (g₀ i j)).re‖ ≤ μ^2) ∧
    ∀ (j : ReducedComponent) (I : Fin 10 → Option Index) (b : Index),
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let product (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • product k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (product k l)))
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (T b k) (cylinderCut n (v k)))‖ ≤ K * (E+Q*μ*H) := by
  obtain ⟨δ,Kjet,Kc,K,Ka,δF,hδ,hKjet,hKc,hK,hKa,hδF,hForce⟩ :=
    exists_eventually_carrierReachedEnergyForcing_of_rates_fixed_chart P M (by omega : 0 < s) hG
  obtain ⟨Kgrad,hKgrad,hGrad⟩ := exists_eventually_carrierReached_forcingGradient_le
  let D := max (2*Kjet) (2*Kgrad)
  let C := CM + (1+6*Real.pi)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hScale := eventually_carrierReached_forcing_scale (D := D) (G := G) hC
  have hAbs := eventually_carrierTimeComm_absorption_small hKa hKc
  have hSmall := (tendsto_weakScale_power (b := 43/4000) (by norm_num)).const_mul Kc
  simp only [mul_zero] at hSmall
  refine ⟨δ,K,δF,hδ,hK,hδF,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hScale,hAbs,hSmall.eventually_lt_const zero_lt_one] with S hS hμ₁ hScale hAbs hSmall
  intro Q hSQ hQmax ε μ cap
  have hS₀ := zero_lt_one.trans hS
  have hQ : 1 ≤ Q := hS.le.trans hSQ
  have hQ₀ := zero_le_one.trans hQ
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hCap : 0 ≤ cap := Real.rpow_nonneg hS₀.le _
  have hCap₂ : 0 ≤ 2*cap := by positivity
  obtain ⟨hScaleGrad,hInv,hScaleB⟩ := hScale Q hSQ hQmax
  have hScaleJet : Kjet*(ε^10)⁻¹*(2*cap) ≤ Q := calc
    _ = (2*Kjet)*(ε^10)⁻¹*cap := by ring
    _ ≤ D*(ε^10)⁻¹*cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hCap
    _ ≤ Q*μ := hScaleGrad
    _ ≤ Q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁.le hQ₀
  have hReach := hForce hε hε₁ Q hQ hμ hμ₁.le hCap₂
    (ENNReal.ofReal_lt_top (r := cap*μ^2)) hScaleJet hInv
  have hGradPrice : Kgrad*(ε^10)⁻¹*max cap (2*cap) ≤ Q*μ := calc
    _ = (2*Kgrad)*(ε^10)⁻¹*cap := by
      rw [max_eq_right (show cap ≤ 2*cap by linarith only [hCap])]
      ring
    _ ≤ D*(ε^10)⁻¹*cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hCap
    _ ≤ Q*μ := hScaleGrad
  filter_upwards [hReach,hGrad s hs hε hε₁ Q hQ hCap hCap₂ hμ hμ₁.le hB₀ hGradPrice le_rfl] with n hn hnGrad
  intro a u g₀ E H hE hH Z z T A hu ha hP hM hZ hNear hRad hRadM hSymm
    hHcap hEcap hHigh hRate hLow hMatch hEntry hComp hMean
  obtain ⟨hTail,hOrd⟩ := hnGrad a u g₀ hMatch hEntry hComp
    (fun k => (hHigh k).trans (ENNReal.ofReal_le_ofReal hHcap))
    (fun k => (hRate k).trans (ENNReal.ofReal_le_ofReal hEcap))
  let B := carrierReachedMeanRate n u + (1+6*Real.pi)*μ^2
  have hB : 0 ≤ B := by
    dsimp only [B]
    have := carrierReachedMeanRate_nonneg n u
    positivity
  have hbS : 1 ≤ S^(1/4000 : ℝ) := Real.one_le_rpow hS.le (by norm_num)
  have hBcap : B ≤ C*(S^(1/4000 : ℝ)*μ^2) := by
    have hB' := mul_le_mul_of_nonneg_left
      (show μ^2 ≤ S^(1/4000 : ℝ)*μ^2 by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hbS (sq_nonneg μ))
      (show 0 ≤ 1+6*Real.pi by positivity)
    dsimp only [B,C]
    nlinarith only [hMean,hB']
  obtain ⟨hSpace,hAngle⟩ := hScaleB hB hBcap (le_rfl (a := μ^2))
  have hPower : ε ^ (-3/2 : ℝ) * cap = S^(43/4000 : ℝ) := by
    dsimp only [ε,cap]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    norm_num
  have hSmall' : ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 := calc
    _ ≤ ε ^ (-3/2 : ℝ) * (Kc*(cap*μ^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHcap hKc) (by positivity)
    _ = Kc * (S^(43/4000 : ℝ)*μ^2) := by rw [← hPower]; ring
    _ ≤ Kc * (S^(43/4000 : ℝ)*μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le)
        (Real.rpow_nonneg hS₀.le _)) hKc
    _ ≤ 1 := hSmall.le
  have hAbs' := hAbs
  dsimp only at hAbs'
  have hAbs'' :
      (2 : ℝ≥0∞)^9 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal (Kc*H) *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤
      (2 : ℝ≥0∞)^9 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal (Kc*(cap*μ^2)) *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) :=
    mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hHcap hKc))) le_rfl)
  refine ⟨hTail, fun j I b => ?_⟩
  exact hn a u (g₀ 2) j hE hH hB (sq_nonneg μ) hu ha hP hM hZ hNear hRad hRadM hSymm
    hSmall' (hAbs''.trans hAbs') (ENNReal.ofReal_le_ofReal hHcap) hEcap hHigh hRate hLow (hComp 2)
    (hTail 2) hOrd hSpace hAngle I b

end QG.Scalar.Geometry.AuxiliaryPrice
