import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenCubicPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierRestartAddition
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmallCarrier

/-! Uniform analytic and contraction bounds for one developed offer and its low addition. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private periodicResidualSlope_eventually const_mul_zero_tendsto zero_add_zero_tendsto from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmallCarrier
open private periodicResidualDifferenceSize_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

def carrierOfferValueBudget (K : ℝ≥0∞) (S η : ℝ) : ℝ≥0∞ :=
  K * ENNReal.ofReal (S^η * weakScale S^2)

def carrierOfferRateBudget (K : ℝ≥0∞) (S η : ℝ) : ℝ≥0∞ :=
  K * ENNReal.ofReal (S^η * weakScale S)

def carrierRestartBudget (c : Constants) (S ξ : ℝ) : ℝ≥0∞ :=
  freeCarrierConstant c * ENNReal.ofReal (weakScale S^2 * S^ξ)

def carrierReopenRadius (S κ : ℝ) : ℝ := weakScale S^3 * S^κ / 14

/-- The analytic chart is fixed, and the radius uses the target exponent.
Both input growth exponents are bounded by a smaller positive exponent.
The determinant margin may be imposed at any fixed positive threshold. -/
theorem eventually_carrierReopen_cubicBall (c : Constants) (s : ℕ)
    {K J : ℝ≥0∞} (hK : K < ∞) (hJ : J < ∞) {r : ℝ≥0} (hr : 0 < r)
    {ε η ξ α κ : ℝ} (hε : 0 < ε) (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop,
      let h := carrierOfferValueBudget J S η + carrierRestartBudget c S ξ
      let w := carrierOfferRateBudget J S η + carrierRestartBudget c S ξ
      let b := carrierRestartBudget c S ξ
      let ρ := carrierReopenRadius S κ
      0 < ρ ∧
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h ρ < ENNReal.ofReal ε ∧
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h ρ ≤ (r : ℝ≥0∞) ∧
      2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h ρ) ≤ (r : ℝ≥0∞) ∧
      periodicResidualDifferenceSize c s K h w b b ≤ ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * ρ) ∧
      periodicResidualSlope c s K (periodicValueBall h ρ) (periodicRateBall w ρ) ≤ (1 / 2 : ℝ≥0∞) := by
  let h (S : ℝ) := carrierOfferValueBudget J S η + carrierRestartBudget c S ξ
  let w (S : ℝ) := carrierOfferRateBudget J S η + carrierRestartBudget c S ξ
  let b (S : ℝ) := carrierRestartBudget c S ξ
  let ρ (S : ℝ) := carrierReopenRadius S κ
  let X (S : ℝ) := S^α * weakScale S
  let C := J + freeCarrierConstant c
  let D := freeCarrierConstant c
  let M := periodicResidualDifferenceSize c s K C C D D
  have hD : D < ∞ := freeCarrierConstant_lt_top c
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨hJ,hD⟩
  have hM : M < ∞ := periodicResidualDifferenceSize_finite c s hK hC hC hD hD
  have hLimX : Tendsto X atTop (𝓝 0) := tendsto_weakScale_power (by linarith)
  have hLimρ : Tendsto ρ atTop (𝓝 0) := by
    have hl := (tendsto_weakScale_power (b := κ / 3) (by linarith)).pow 3
    have hl' := hl.div_const (14 : ℝ)
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div] at hl'
    apply hl'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    change (S ^ (κ / 3) * weakScale S)^3 / 14 = weakScale S^3 * S^κ / 14
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
    ring
  have hOfReal {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun S => ENNReal.ofReal (f S)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ f) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
  have hDivisor : Tendsto (fun S : ℝ => S ^ (κ - 3 * α)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hThreshold := (tendsto_atTop.mp hDivisor) (28 * M.toReal)
  have hBounds : ∀ᶠ S : ℝ in atTop, 0 ≤ X S ∧ X S ≤ 1 ∧
      h S ≤ C * ENNReal.ofReal ((X S)^2) ∧ w S ≤ C * ENNReal.ofReal (X S) ∧
      b S ≤ D * ENNReal.ofReal ((X S)^2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hLimX.eventually_le_const zero_lt_one]
      with S hS hX
    have hμ : 0 ≤ weakScale S := weakScale_nonneg hS
    have hSα : 1 ≤ S^α := Real.one_le_rpow hS hα
    have hSα₂ : S^α ≤ (S^α)^2 := by nlinarith
    have hηS := Real.rpow_le_rpow_of_exponent_le hS hη
    have hξS := Real.rpow_le_rpow_of_exponent_le hS hξ
    have hX₀ : 0 ≤ X S := mul_nonneg (by linarith) hμ
    have hQuad (e : ℝ) (he : S^e ≤ S^α) : S^e * weakScale S^2 ≤ (X S)^2 := by
      rw [show (X S)^2 = (S^α)^2 * weakScale S^2 from mul_pow _ _ _]
      exact mul_le_mul_of_nonneg_right (he.trans hSα₂) (sq_nonneg _)
    have hB : b S ≤ D * ENNReal.ofReal ((X S)^2) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hQuad ξ hξS)) D
    refine ⟨hX₀,hX,?_,?_,hB⟩
    · change carrierOfferValueBudget J S η + b S ≤ _
      rw [show C = J + D from rfl, add_mul]
      exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hQuad η hηS)) J) hB
    · change carrierOfferRateBudget J S η + b S ≤ _
      rw [show C = J + D from rfl, add_mul]
      exact add_le_add
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hηS hμ)) J)
        (hB.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by nlinarith)) D))
  have hLimH : Tendsto h atTop (𝓝 0) := by
    have hsq : Tendsto (fun S => (X S)^2) atTop (𝓝 0) := by simpa using hLimX.pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (const_mul_zero_tendsto (hOfReal hsq) hC)
      (.of_forall fun _ => bot_le) (hBounds.mono fun _ he => he.2.2.1)
  have hLimW : Tendsto w atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (const_mul_zero_tendsto (hOfReal hLimX) hC)
      (.of_forall fun _ => bot_le) (hBounds.mono fun _ he => he.2.2.2.1)
  have hLimB : Tendsto (fun S => periodicValueBall (h S) (ρ S)) atTop (𝓝 0) :=
    zero_add_zero_tendsto hLimH (const_mul_zero_tendsto (hOfReal hLimρ) affineValueConstant_lt_top)
  have hLimC : Tendsto (fun S => periodicRateBall (w S) (ρ S)) atTop (𝓝 0) :=
    zero_add_zero_tendsto hLimW (const_mul_zero_tendsto (hOfReal hLimρ) affineRateConstant_lt_top)
  have hEval := const_mul_zero_tendsto hLimB (show ‖(auxFourierNormalization : ℂ)‖ₑ < ∞ by simp)
  have hTaylor := const_mul_zero_tendsto
    (const_mul_zero_tendsto hLimB (show (Fintype.card ValueIndex : ℝ≥0∞) < ∞ by simp))
    (show 2 * normalizedProductConstant s < ∞ from
      ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top))
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  filter_upwards [hBounds, hThreshold, eventually_gt_atTop (1 : ℝ),
    hEval.eventually_lt_const (ENNReal.ofReal_pos.mpr hε), hEval.eventually_lt_const hr',
    hTaylor.eventually_lt_const hr', periodicResidualSlope_eventually c s hK hLimB hLimC]
    with S hB hT hS he₀ he₁ ht hs
  obtain ⟨hX₀,hX₁,hh,hw,hb⟩ := hB
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < weakScale S := by
    unfold weakScale
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hρ : 0 < ρ S := div_pos (mul_pos (pow_pos hμ 3) (Real.rpow_pos_of_pos hS₀ _)) (by norm_num)
  refine ⟨hρ,he₀,he₁.le,ht.le,?_,hs⟩
  have hPow (n : ℕ) : ENNReal.ofReal ((X S)^n) = (ENNReal.ofReal (X S))^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hX₀ _), ih]
  rw [hPow] at hh hb
  have hEN₁ : ENNReal.ofReal (X S) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hX₁
  refine (periodicResidualDifferenceSize_cubic c s hEN₁ hh hw hb hb).trans ?_
  change M * (ENNReal.ofReal (X S))^3 ≤ ENNReal.ofReal ((1 - (1 / 2 : ℝ)) * ρ S)
  rw [← hPow, ← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  have hScale : S^(κ - 3*α) * (S^α)^3 = S^κ := by
    rw [← Real.rpow_mul_natCast hS₀.le, ← Real.rpow_add hS₀]
    norm_num
    ring_nf
  have hMineq : M.toReal * (S^α)^3 ≤ S^κ / 28 := by
    calc
      _ = ((28 * M.toReal) * (S^α)^3) / 28 := by ring
      _ ≤ (S^(κ - 3*α) * (S^α)^3) / 28 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT (by positivity)) (by norm_num)
      _ = _ := by rw [hScale]
  calc
    _ = (M.toReal * (S^α)^3) * weakScale S^3 := by dsimp only [X]; ring
    _ ≤ (S^κ / 28) * weakScale S^3 := mul_le_mul_of_nonneg_right hMineq (pow_nonneg hμ.le _)
    _ = _ := by dsimp only [ρ, carrierReopenRadius]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
