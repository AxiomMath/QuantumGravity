import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientTail
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeLocalGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! The gradient truncation error and the complementary inactive input band. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion
open Geometry.Dirichlet
open private positionBump_abs_le_one edgeTaper_measurable edgePrimeTaper_measurable
  edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_injective from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private taperedFourierMap taperedFourierMap_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private taperedVector from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private centerMultiply_eq_vectorRealMul from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- When the dimensionless band edge reaches the input ball radius,
the gradient Taylor error is bounded by a constant times its square root. -/
theorem newton_taper_tail (c : Constants) :
    let G := (trialEinsteinPhysicalGradient c).gradient
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {j : ℕ}, 3 ≤ j → ∀ z : ↥freeSpace, ‖z‖ ≤ r →
      ∀ {u : ℝ}, 0 < u → 1 ≤ c.length * u * Real.exp ((j : ℝ) ^ 4) →
      ‖trialTaylorCutoff G ((j ^ 4 - 2) + 1) z - G z‖ ≤ C * Real.sqrt u := by
  intro G
  obtain ⟨r, C, hr, hC, hTail⟩ := newton_gradient_tail c
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨r, C * Real.sqrt c.length, hr, mul_pos hC (Real.sqrt_pos.mpr hLength), ?_⟩
  intro j hj z hz u _ hEdge
  let a := (j : ℝ) ^ 4
  have hMul : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hFreq : Real.exp (-a) ≤ c.length * u :=
    le_of_mul_le_mul_right (hMul.trans_le hEdge) (Real.exp_pos a)
  have hExp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [a]; positivity))
  have hSquare : Real.exp (-a) ^ 2 ≤ c.length * u :=
    (by simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left hExp (Real.exp_pos (-a)).le : Real.exp (-a) ^ 2 ≤ Real.exp (-a)).trans hFreq
  have hRoot : Real.exp (-a) ≤ Real.sqrt (c.length * u) := by
    simpa only [Real.sqrt_sq (Real.exp_pos (-a)).le] using Real.sqrt_le_sqrt hSquare
  calc
    _ ≤ C * Real.exp (-a) := hTail hj z hz
    _ ≤ C * Real.sqrt (c.length * u) := mul_le_mul_of_nonneg_left hRoot hC.le
    _ = _ := by rw [Real.sqrt_mul hLength.le, mul_assoc]

/-- If a Fourier test is supported below the lower ramp, the installed
localizer kills it at every center. -/
theorem newton_taper_localize_zero (c : Constants) (F : Profiles) {j : ℕ} (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : 1 ≤ ℓ) {u : ℝ}
    (hEdge : c.length * u * Real.exp ((j : ℝ) ^ 4) < 1) {v : Amp} (hv : X 2 v)
    (hSupport : ∀ k, u ≤ ‖k‖ → v k = 0) (b : Space3) :
    (newtonEdgeOperators c F j hj hq ℓ hℓ).localize b (newtonPoint v) = 0 := by
  let θ (k : Space3) := trialThetaAtLowerEdge F j q (omega c 1 k)
  have hθ : Measurable θ := edgeTaper_measurable c F j
  have hθ₁ (k : Space3) := trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ (k : Space3) := trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hCut (k : Space3) (hk : ‖k‖ < u) : θ k = 0 := by
    have hArg : omega c 1 k * Real.exp ((j : ℝ) ^ 4) ≤ q := calc
      _ ≤ c.length * u * Real.exp ((j : ℝ) ^ 4) := by
        rw [omega, one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.le hLength) (Real.exp_pos _).le
      _ ≤ q := hEdge.le.trans hq
    unfold θ trialThetaAtLowerEdge
    rw [F.stepLower _ ((div_le_iff₀ (zero_lt_one.trans_le hq)).mpr (by rwa [one_mul])), zero_mul]
  have hFourier : taperedFourierMap hθ (taper_abs hθ₁) (weakHilbert (trialStrongPoint hv)) = 0 := by
    apply Lp.ext
    filter_upwards [taperedFourierMap_ae hθ (taper_abs hθ₁) hv,
      Lp.coeFn_zero (PiLp 2 (fun _ : Component => ℂ)) 2 (volume : Measure Space3)] with k hk h0
    rw [hk, h0]
    ext i
    change (θ k : ℂ) * v k i = 0
    by_cases h : u ≤ ‖k‖
    · simp only [hSupport k h, Pi.zero_apply, mul_zero]
    · simp only [hCut k (lt_of_not_ge h), Complex.ofReal_zero, zero_mul]
  have hInput : trialEinsteinTaperedPosition hθ (taper_abs hθ₁) (weakHilbert (trialStrongPoint hv)) = 0 := by
    simp only [trialEinsteinTaperedPosition, trialEinsteinCenterPositionMap,
      ContinuousLinearMap.comp_apply, hFourier, map_zero]
  obtain ⟨B, _, hB⟩ := newton_bump_bound
  rw [newton_point_eq hv]
  apply weakHilbert_injective
  rw [trialEinsteinInstalledLocalizer_eq (newtonEdgeOperators c F j hj hq ℓ hℓ)
    (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul ℓ⁻¹)).measurable)
    (fun k => positionBump_abs_le_one (ℓ⁻¹ • k)) (trialPositionBump_scaled_integrable ℓ hℓ)
    hθ hθ₁ (edgeTaper_zero c F j hj hq) hθ' hθ'₁ b (hB ℓ hℓ₁ b) (trialStrongPoint hv), hInput]
  simp only [centerMultiply_eq_vectorRealMul (hB ℓ hℓ₁ b), map_zero]

end QG.Scalar.Laboratory
