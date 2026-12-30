import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated
import QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum

/-! Weighted square integrability of the time mass kernel at a fixed center. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set

open private timeKernel_polynomial timeKernel_scale_sq from QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated
open private frameSpectrumWeight frameSpectrumWeight_memLp from QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum

set_option autoImplicit false

theorem flight_frame_time_mass_price (n : ℕ) :
    ∃ p : ℕ, ∃ C ≥ (0:ℝ), ∀ ξ : Space3,
      let f := fun k : Space3 => (bracket k)^n * |flightFrameTimeMass k 1 ξ| * ‖k‖⁻¹
      MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C * (1+‖ξ‖)^p := by
  let d := n + 6
  let A : ℝ := 112 * 2^d * Real.exp 1 * (d.factorial : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2*d, A * lpNorm frameSpectrumWeight 2 volume, mul_nonneg hA lpNorm_nonneg, ?_⟩
  intro ξ f
  let B := 1 + ‖ξ‖
  let s := flightFrameTimeScale 1 ξ
  let M := A * B^(2*d)
  have hB : 1 ≤ B := le_add_of_nonneg_right (norm_nonneg ξ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hs : 0 < s := zero_lt_one.trans_le (flightFrameTimeScale.one zero_le_one ξ)
  have hs₂ : s^2 ≤ B := timeKernel_scale_sq (right_mem_Icc.mpr zero_le_one) ξ
  have hM : 0 ≤ M := mul_nonneg hA (pow_nonneg hB₀ _)
  have hMajor : MemLp (M • frameSpectrumWeight) 2 volume := frameSpectrumWeight_memLp.const_smul M
  have hPoint (k : Space3) : ‖f k‖ ≤ (M • frameSpectrumWeight) k := by
    let r := ‖k-ξ‖
    let R := 1 + r
    let Q := r^2 / (2*s^2)
    have hr : 0 ≤ r := norm_nonneg _
    have hR : 1 ≤ R := le_add_of_nonneg_right hr
    have hBR : 0 ≤ B*R := mul_nonneg hB₀ (zero_le_one.trans hR)
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hDistance : ‖k‖ ≤ r + ‖ξ‖ := by
      calc
        ‖k‖ = ‖(k-ξ)+ξ‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hBase : 1 + ‖k‖ ≤ B*R := by
      dsimp only [B, R]
      nlinarith only [hDistance, mul_nonneg hr (norm_nonneg ξ)]
    have hPoly : 1 + ‖k‖ + ‖ξ‖ ≤ 2 * (B*R) := by
      have hExpand : B ≤ B*R := le_mul_of_one_le_right hB₀ hR
      dsimp only [B] at hExpand
      linarith only [hBase, hExpand]
    have hBracket : bracket k ≤ B*R :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [norm_nonneg k]⟩ :
        bracket k ≤ 1 + ‖k‖).trans hBase
    have hSquared : 1 + ‖k‖^2 ≤ (B*R)^2 := by
      calc
        _ ≤ (1 + ‖k‖)^2 := by nlinarith only [norm_nonneg k]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hBase 2
    have hRadius : R ≤ 2*B*(1+Q) := by
      have hr₂ : r^2 = 2*s^2*Q := by
        dsimp only [Q]
        field_simp [hs.ne']
      calc
        _ ≤ 2 + r^2 := by dsimp only [R]; nlinarith only [sq_nonneg (r-1)]
        _ = 2 + 2*s^2*Q := by rw [← hr₂]
        _ ≤ 2*B*(1+Q) := by
          nlinarith only [hB, mul_nonneg (sub_nonneg.mpr hs₂) hQ]
    have hMoment : (1+Q)^d ≤ Real.exp (1+Q) * (d.factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp
        (Real.pow_div_factorial_le_exp (1+Q) (by positivity) d)
    have hGaussian : (B*R)^d * Real.exp (-Q) ≤
        (2*B^2)^d * (Real.exp 1 * (d.factorial : ℝ)) := by
      have hProd : B*R ≤ (2*B^2)*(1+Q) :=
        (mul_le_mul_of_nonneg_left hRadius hB₀).trans_eq (by ring)
      calc
        _ ≤ ((2*B^2)*(1+Q))^d * Real.exp (-Q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBR hProd _) (Real.exp_nonneg _)
        _ = (2*B^2)^d * ((1+Q)^d * Real.exp (-Q)) := by rw [mul_pow, mul_assoc]
        _ ≤ (2*B^2)^d * ((Real.exp (1+Q) * (d.factorial : ℝ)) * Real.exp (-Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMoment (Real.exp_nonneg _))
            (by positivity)
        _ = _ := by rw [mul_right_comm (Real.exp (1+Q)), ← Real.exp_add, add_neg_cancel_right]
    have hMass : |flightFrameTimeMass k 1 ξ| ≤ 7 * (2*(B*R))^4 * Real.exp (-Q) := by
      have hEstimate := (timeKernel_polynomial k (right_mem_Icc.mpr zero_le_one) ξ).1
      rw [neg_div] at hEstimate
      exact hEstimate.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPoly 4) (by norm_num))
          (Real.exp_nonneg _))
    have hPrice : (bracket k)^n * |flightFrameTimeMass k 1 ξ| * (1+‖k‖^2) ≤ M := by
      have hBracket₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
      calc
        _ ≤ ((B*R)^n * (7 * (2*(B*R))^4 * Real.exp (-Q))) * (B*R)^2 :=
          mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ hBracket₀ hBracket _) hMass (abs_nonneg _) (by positivity))
            hSquared (by positivity) (by positivity)
        _ = 112 * ((B*R)^d * Real.exp (-Q)) := by
          rw [show d = (n+4)+2 from rfl, pow_add (B*R) (n+4) 2, pow_add (B*R) n 4, mul_pow]
          ring
        _ ≤ 112 * ((2*B^2)^d * (Real.exp 1 * (d.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hGaussian (by norm_num)
        _ = M := by
          dsimp only [M, A]
          rw [mul_pow, ← pow_mul]
          ring
    have hf₀ : 0 ≤ f k := by dsimp only [f]; unfold bracket; positivity
    rw [Real.norm_of_nonneg hf₀]
    change (bracket k)^n * |flightFrameTimeMass k 1 ξ| * ‖k‖⁻¹ ≤ _
    rw [Pi.smul_apply, smul_eq_mul, frameSpectrumWeight, mul_inv_rev, ← mul_assoc M]
    exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity)).2 hPrice |>.trans_eq (div_eq_mul_inv _ _))
      (inv_nonneg.mpr (norm_nonneg k))
  have hMeas : AEStronglyMeasurable f volume := by
    have hCoord (i : Axis) : Continuous (fun k : Space3 => (k-ξ) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_id.sub continuous_const)
    have hDot : Continuous (fun k : Space3 =>
        ∑ i : Axis, flightFrameTimeGrad ξ i * (k-ξ) i) :=
      continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (hCoord i)
    have hMass : Continuous (fun k : Space3 => flightFrameTimeMass k 1 ξ) := by
      unfold flightFrameTimeMass flightFrameTimeBell
      fun_prop
    exact (((by unfold bracket; fun_prop : Continuous bracket).pow n).measurable.mul
      hMass.abs.measurable |>.mul continuous_norm.measurable.inv).aestronglyMeasurable
  refine ⟨hMajor.mono' hMeas (.of_forall hPoint), (lpNorm_mono_real hMajor hPoint).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM]
  dsimp only [M, B]
  ring

end QG.Scalar.Fields
