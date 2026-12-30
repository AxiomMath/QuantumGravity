import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The aperture, carrier and Gram precision on the scheduled grazing scales. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Each fixed precision requirement holds on the same physical aperture
schedule, uniformly before selecting the endpoint or carrier direction. -/
theorem pilotGrazingReciprocal_eventuallyScale
    {δ κ₀ B C A price α : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ₀) (hB : 0 < B)
    (hPrice : 0 < price) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop,
      let ε := (N : ℝ)^(-(1/4) : ℝ)
      let d := δ*ε^4
      let K := κ₀*(ε^9)⁻¹
      let width := ε^4
      0 < N ∧ 0 < ε ∧ 0 < d ∧ 1 ≤ K ∧ d ≤ 1 ∧ 1 ≤ K*d^2 ∧
        d = δ/(N:ℝ) ∧ K = κ₀*(N:ℝ)^(9/4:ℝ) ∧
        width + Real.sqrt width ≤ 1 ∧ Real.sqrt width = Real.sqrt (1/(N:ℝ)) ∧
        2*Real.pi/d ≤ B*K*d ∧ B*d ≤ 1/4 ∧ B*d ≤ α*Real.sqrt width ∧
        3*(C*Real.sqrt width + A/(K*width)) ≤ price := by
  let ε (N : ℕ) := (N:ℝ)^(-(1/4):ℝ)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2lim : Tendsto (fun N => ε N^2) atTop (𝓝 0) := by
    simpa using hεlim.pow 2
  have h4lim : Tendsto (fun N => ε N^4) atTop (𝓝 0) := by
    simpa using hεlim.pow 4
  have h5lim : Tendsto (fun N => ε N^5) atTop (𝓝 0) := by
    simpa using hεlim.pow 5
  have h9lim : Tendsto (fun N => ε N^9) atTop (𝓝 0) := by
    simpa using hεlim.pow 9
  have hdlim : Tendsto (fun N => δ*ε N^4) atTop (𝓝 0) := by
    simpa using h4lim.const_mul δ
  have hMargin : Tendsto (fun N => (B*δ)*ε N^2) atTop (𝓝 0) := by
    simpa using h2lim.const_mul (B*δ)
  have hCover : Tendsto (fun N => B*(δ*ε N^4)) atTop (𝓝 0) := by
    simpa using hdlim.const_mul B
  have hSmall : Tendsto (fun N => ε N^4 + ε N^2) atTop (𝓝 0) := by
    simpa using h4lim.add h2lim
  have hGram : Tendsto (fun N => 3*(C*ε N^2 + (A/κ₀)*ε N^5)) atTop (𝓝 0) := by
    simpa using ((h2lim.const_mul C).add (h5lim.const_mul (A/κ₀))).const_mul 3
  have hd2 : 0 < κ₀*δ^2 := by positivity
  have hRound : 0 < (B*κ₀*δ^2)/(2*Real.pi) := by positivity
  filter_upwards [eventually_gt_atTop 0, hεlim.eventually_lt_const hd2,
    hεlim.eventually_lt_const hRound, h9lim.eventually_lt_const hκ,
    hdlim.eventually_lt_const (zero_lt_one : (0:ℝ) < 1),
    hMargin.eventually_lt_const hα, hCover.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    hSmall.eventually_lt_const (zero_lt_one : (0:ℝ) < 1), hGram.eventually_lt_const hPrice]
    with N hN hScale hSpacing hK hD hAngle hRad hWidth hPrec
  intro ε₁ d K width
  change ε N < κ₀*δ^2 at hScale
  change ε N < (B*κ₀*δ^2)/(2*Real.pi) at hSpacing
  change ε N^9 < κ₀ at hK
  change δ*ε N^4 < 1 at hD
  change (B*δ)*ε N^2 < α at hAngle
  change B*(δ*ε N^4) < 1/4 at hRad
  change ε N^4 + ε N^2 < 1 at hWidth
  change 3*(C*ε N^2 + (A/κ₀)*ε N^5) < price at hPrec
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hε : 0 < ε N := Real.rpow_pos_of_pos hN' _
  have hd : 0 < d := by change 0 < δ*ε N^4; positivity
  have hK' : 0 < K := by change 0 < κ₀*(ε N^9)⁻¹; positivity
  have eWidth : width = 1/(N:ℝ) := by
    change (ε N)^4 = _
    unfold ε
    rw [← Real.rpow_mul_natCast hN'.le, show (-(1/4):ℝ)*(4:ℕ) = -1 by norm_num,
      Real.rpow_neg_one,one_div]
  have eK : K = κ₀*(N:ℝ)^(9/4:ℝ) := by
    change κ₀*((ε N)^9)⁻¹ = _
    unfold ε
    rw [← Real.rpow_mul_natCast hN'.le, ← Real.rpow_neg hN'.le]
    norm_num
  have eSqrt : Real.sqrt width = (ε N)^2 := by
    change Real.sqrt ((ε N)^4) = _
    rw [show (ε N)^4 = ((ε N)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have eScale : K*d^2 = (κ₀*δ^2)/(ε N) := by
    change κ₀*((ε N)^9)⁻¹*(δ*ε N^4)^2 = _
    field_simp
  have ePrec : A/(K*width) = (A/κ₀)*(ε N)^5 := by
    change A/(κ₀*((ε N)^9)⁻¹*(ε N)^4) = _
    field_simp
  refine ⟨hN,hε,hd,?_,hD.le,?_,?_,eK,?_,congrArg Real.sqrt eWidth,?_,hRad.le,?_,?_⟩
  · change 1 ≤ κ₀*((ε N)^9)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact hK.le
  · rw [eScale,le_div_iff₀ hε,one_mul]
    exact hScale.le
  · change δ*width = _
    rw [eWidth]
    ring
  · simpa only [eSqrt] using hWidth.le
  · apply (div_le_iff₀ hd).mpr
    rw [mul_assoc (B*K) d d,← pow_two,mul_assoc B K,eScale,← mul_div_assoc,le_div_iff₀ hε]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hSpacing.le]
  · rw [eSqrt]
    change B*(δ*(ε N)^4) ≤ α*(ε N)^2
    calc
      _ = ((B*δ)*(ε N)^2)*(ε N)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAngle.le (sq_nonneg _)
  · rw [eSqrt,ePrec]
    exact hPrec.le

end QG.Scalar.Measurements.Stations
