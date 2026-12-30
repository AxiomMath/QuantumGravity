import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenForcingFromAcceleration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenForcingGradient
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
/-- The reached order-44 energy forcing uses the order-ten bounds, the small
real chart, the low rates and the phase mean price.
The ordinary gradient, row sizes, time rate and absorption price are
supplied by the same cutoff orbit and original entrance. -/
theorem exists_eventually_carrierReachedHighEnergyForcing_frozen_of_mixed_bootstrap {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 2 ≤ s)
    {G B₀ CM L₀ γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000) (hG : 0 ≤ G) (hB₀ : 0 ≤ B₀) (hCM : 0 ≤ CM) (hL₀ : 0 ≤ L₀) :
    ∃ δ K : ℝ, ∃ δF : ℝ≥0∞, 0 < δ ∧ 0 ≤ K ∧ 0 < δF ∧
    ∀ᶠ S : ℝ in atTop,
    ∀ (Q : ℝ), S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-γ)
    let εLow := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ {Fcap : ℝ≥0∞}, Fcap < ∞ →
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
    P.Fits s a → M.Fits s a →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L₀*μ^2)) →
    (∀ θ x, let y j := (evalMode 0 (sourceDensity s (a j)) θ x).re
      (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    H ≤ cap*μ^2 → E ≤ (2*cap)*μ →
    (∀ k, carrierRescaledNorm εLow 5 (fun l ξ => cylinderCut n (u (.inl k)) (l,ξ)) ≤ ENNReal.ofReal (cap*μ^2)) →
    (∀ k : ReducedRate, carrierRescaledNorm εLow 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal ((2*cap)*μ)) →
    (∀ j, let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ Fcap) →
    carrierReachedConfigurationHigh ε 22 n u ≤ H →
    (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u (.inr k)))).re‖ ≤ G*Q*μ) →
    (∀ b k l, (fun ξ => g₀ b k (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a k)) l) →
    (∀ b k, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g₀ b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₀) →
    (∀ b k, u (.inr (b.succ,k)) = cylinderCut n (g₀ b k) + cylinderCutDerivative Q n b (u (.inl k))) →
    carrierReachedMeanRate n u ≤ CM*(S^(γ/2)*μ^2) →
    (∀ i j θ x, ‖(evalMode 0 (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n 0 θ x (g₀ i j)).re‖ ≤ μ^2) ∧
    ∀ (j : ReducedComponent) (I : Fin 44 → Option Index) (b : Index),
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
      (∑ k, comm (T b k) (cylinderCut n (v k)))‖ ≤ K * ((1+Q*μ^2)*E+Q*μ*H) := by
  obtain ⟨δ,Kjet,Kc,K,Ka,δF,δ₀,hδ,hKjet,hKc,hK,hKa,hδF,hδ₀,hForce⟩ :=
    exists_eventually_carrierReachedHighEnergyForcing_frozen_of_acceleration P M (by omega : 0 < s) hG hL₀
  obtain ⟨Kgrad,hKgrad,hGrad⟩ := exists_eventually_carrierReached_forcingGradient_le_frozen
  let D := max (2*Kjet) (2*Kgrad)
  let C := CM + (1+6*Real.pi)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hScale := eventually_carrierReached_forcing_scale (D := D) (G := G) hC
  have hScaleHigh := eventually_carrierReached_high_forcing_scale (G := G) hγ hγ₁ hC
  have hAbs := eventually_carrierHighTimeComm_absorption_small hKa
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hKc) hγ₁
  have hEntranceLim : Tendsto (fun S : ℝ => ENNReal.ofReal (L₀ * weakScale S ^ 2)) atTop (𝓝 0) := by
    have h := ((weakScale_tendsto_zero.pow 2).const_mul L₀)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,ENNReal.ofReal_zero,Function.comp_def]
      using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hFixedLim : Tendsto (fun S : ℝ => 2^43*(Kc*L₀*weakScale S^2)) atTop (𝓝 0) := by
    simpa only [← mul_assoc,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      ((weakScale_tendsto_zero.pow 2).const_mul (2^43 * Kc * L₀))
  have hSmall := (tendsto_weakScale_power (b := 3/2*γ+1/100) (by linarith)).const_mul Kc
  simp only [mul_zero] at hSmall
  refine ⟨δ,K,δF,hδ,hK,hδF,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hScale,hScaleHigh,hAbs,hSmall.eventually_lt_const zero_lt_one,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).eventually_ge_atTop L₀,
    hEntranceLim.eventually_lt_const hδ₀, hFixedLim.eventually_lt_const (show (0:ℝ) < 1/32 by norm_num)]
    with S hS hμ₁ hScale hScaleHigh hAbs hSmall hLcap hEntrance hFixed
  intro Q hSQ hQmax ε εLow μ cap Fcap hFcap
  have hS₀ := zero_lt_one.trans hS
  have hQ : 1 ≤ Q := hS.le.trans hSQ
  have hQ₀ := zero_le_one.trans hQ
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by linarith)
  have hεLow : 0 < εLow := Real.rpow_pos_of_pos hS₀ _
  have hεLow₁ : εLow ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hCap : 0 ≤ cap := Real.rpow_nonneg hS₀.le _
  have hCap₂ : 0 ≤ 2*cap := by positivity
  have hScaleGrad := (hScale Q hSQ hQmax).1
  obtain ⟨hInv,hScaleB⟩ := hScaleHigh Q hSQ hQmax
  have hScaleJet : Kjet*(εLow^10)⁻¹*(2*cap) ≤ Q := calc
    _ = (2*Kjet)*(εLow^10)⁻¹*cap := by ring
    _ ≤ D*(εLow^10)⁻¹*cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hCap
    _ ≤ Q*μ := hScaleGrad
    _ ≤ Q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ₁.le hQ₀
  have hReach := hForce hε hε₁ hεLow hεLow₁ Q hQ hμ hμ₁.le hCap₂
    hFcap hScaleJet hInv hEntrance.le hFixed.le
  have hGradPrice : Kgrad*(εLow^10)⁻¹*max cap (2*cap) ≤ Q*μ := calc
    _ = (2*Kgrad)*(εLow^10)⁻¹*cap := by
      rw [max_eq_right (show cap ≤ 2*cap by linarith only [hCap])]
      ring
    _ ≤ D*(εLow^10)⁻¹*cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hCap
    _ ≤ Q*μ := hScaleGrad
  filter_upwards [hReach,hGrad s hs hεLow hεLow₁ Q hQ hCap hCap₂ hμ hμ₁.le hB₀ hGradPrice le_rfl] with n hn hnGrad
  intro a u g₀ E H hE hH Z z T A hu ha hP hM hZ hPa hMa hEntrance₀ hBall hNear hRad hRadM hSymm
    hHcap hEcap hHighLow hRateLow hAcceleration hHigh hRate hLow hMatch hEntry hComp hMean
  have hFixedLow j := (modeSourceNorm_order_mono (by decide : 2 ≤ 44) 1 _).trans
    ((hEntrance₀ j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLcap (sq_nonneg μ))))
  obtain ⟨hTail,hOrd⟩ := hnGrad a u g₀ hMatch hEntry hComp hFixedLow hHighLow hRateLow
  let B := carrierReachedMeanRate n u + (1+6*Real.pi)*μ^2
  have hB : 0 ≤ B := by
    dsimp only [B]
    have := carrierReachedMeanRate_nonneg n u
    positivity
  have hbS : 1 ≤ S^(γ/2) := Real.one_le_rpow hS.le (by linarith)
  have hBcap : B ≤ C*(S^(γ/2)*μ^2) := by
    have hB' := mul_le_mul_of_nonneg_left
      (show μ^2 ≤ S^(γ/2)*μ^2 by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hbS (sq_nonneg μ))
      (show 0 ≤ 1+6*Real.pi by positivity)
    dsimp only [B,C]
    nlinarith only [hMean,hB']
  obtain ⟨hSpace,hAngle⟩ := hScaleB hBcap (le_rfl (a := μ^2))
  have hPower : ε ^ (-3/2 : ℝ) * cap = S^(3/2*γ+1/100 : ℝ) := by
    dsimp only [ε,cap]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    congr 1
    ring
  have hSmall' : ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 := calc
    _ ≤ ε ^ (-3/2 : ℝ) * (Kc*(cap*μ^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHcap hKc) (by positivity)
    _ = Kc * (S^(3/2*γ+1/100 : ℝ)*μ^2) := by rw [← hPower]; ring
    _ ≤ Kc * (S^(3/2*γ+1/100 : ℝ)*μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le)
        (Real.rpow_nonneg hS₀.le _)) hKc
    _ ≤ 1 := hSmall.le
  have hAbs' :
      (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal (Kc*(cap*μ^2)) *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/32) := by
    let X := (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      ENNReal.ofReal (Kc*(cap*μ^2)) * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞))
    change X ≤ ENNReal.ofReal (1/32)
    have hTwo : ENNReal.ofReal 2 = 2 := by norm_num
    have heq : (2 : ℝ≥0∞) * X =
        (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
          ENNReal.ofReal ((2*Kc)*(cap*μ^2)) * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) := by
      dsimp only [X]
      rw [show (2*Kc)*(cap*μ^2) = 2*(Kc*(cap*μ^2)) by ring,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), hTwo]
      ac_rfl
    have h := hAbs
    change _ ≤ _ at h
    rw [← heq] at h
    have hHalf : ENNReal.ofReal (1/2) * (2 : ℝ≥0∞) = 1 := by
      rw [← hTwo,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num
    calc
      X = ENNReal.ofReal (1/2) * (2*X) := by rw [← mul_assoc,hHalf,one_mul]
      _ ≤ ENNReal.ofReal (1/2) * ENNReal.ofReal (1/16) := mul_le_mul' le_rfl h
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
  have hAbs'' :
      (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal (Kc*H) *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤
      (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal (Kc*(cap*μ^2)) *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) :=
    mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hHcap hKc))) le_rfl)
  refine ⟨hTail, fun j I b => ?_⟩
  exact hn a u (g₀ 2) j hE hH hB (sq_nonneg μ) hu ha hP hM hZ hPa hMa hEntrance₀ hBall hNear hRad hRadM hSymm
    hSmall' (hAbs''.trans hAbs') hAcceleration hRateLow hHigh hRate hLow (hComp 2)
    (hTail 2) hOrd hSpace hAngle I b

end QG.Scalar.Geometry.AuxiliaryPrice
