import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBalance

/-! Integrating the low- and high-frequency estimates at one common tolerance. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set Filter
open scoped Topology

open private timeKernel_width_sq from QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated

set_option autoImplicit false

private theorem timeSplitSum_high (p a h j : ℕ) {s w W : ℝ}
    (hs : 0 < s) (hw : 0 < w) (hW : 0 < W) (hWidth : W ≤ 2 * w^2)
    (hHigh : s ≤ W^(p+4)) :
    let N := a+4+(p+4)*(h+j)
    W^a * s^h * (w⁻¹)^(2*N) ≤ 2^N * (s⁻¹)^j / W^4 := by
  intro N
  have hRatio : W * (w⁻¹)^2 ≤ 2 := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hw 2)).2 hWidth
  have hPrice : W^(a+4) * s^(h+j) * (w⁻¹)^(2*N) ≤ 2^N := by
    calc
      _ ≤ W^(a+4) * (W^(p+4))^(h+j) * (w⁻¹)^(2*N) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hHigh _) (by positivity)) (by positivity)
      _ = (W * (w⁻¹)^2)^N := by
        rw [← pow_mul, ← pow_add, mul_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hRatio _
  apply (le_div_iff₀ (pow_pos hW 4)).2
  rw [show 2^N * (s⁻¹)^j = 2^N / s^j by rw [inv_pow, div_eq_mul_inv]]
  apply (le_div_iff₀ (pow_pos hs j)).2
  calc
    _ = W^(a+4) * s^(h+j) * (w⁻¹)^(2*N) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := hPrice

private theorem timeSplitSum_clip {b c : Space3 → ℝ}
    (hb : Integrable b) (hc : Measurable c) (hb₀ : ∀ ξ, 0 ≤ b ξ) (hc₀ : ∀ ξ, 0 ≤ c ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioc (0:ℝ) 1, Integrable (fun ξ => min (b ξ) (c ξ * η)) ∧
      (∫ ξ, min (b ξ) (c ξ * η)) ≤ ε := by
  let η (r : ℕ) := ((r : ℝ)+1)⁻¹
  let F (r : ℕ) (ξ : Space3) := min (b ξ) (c ξ * η r)
  have hMeas (r : ℕ) : AEStronglyMeasurable (F r) volume :=
    (hb.aemeasurable.min (hc.mul measurable_const).aemeasurable).aestronglyMeasurable
  have hMajor (r : ℕ) : ∀ᵐ ξ ∂volume, ‖F r ξ‖ ≤ b ξ := .of_forall fun ξ => by
    have hη (r : ℕ) : 0 ≤ η r := by dsimp only [η]; positivity
    rw [Real.norm_of_nonneg (le_min (hb₀ ξ) (mul_nonneg (hc₀ ξ) (hη r)))]
    exact min_le_left _ _
  have hηLim : Tendsto η atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have hPoint : ∀ᵐ ξ ∂volume, Tendsto (fun r => F r ξ) atTop (𝓝 0) := .of_forall fun ξ => by
    simpa only [F, mul_zero, min_eq_right (hb₀ ξ)] using
      (tendsto_const_nhds (x := b ξ)).min (hηLim.const_mul (c ξ))
  have hLim := tendsto_integral_of_dominated_convergence b hMeas hb hMajor hPoint
  rw [integral_zero] at hLim
  have hEventually : ∀ᶠ r in atTop, (∫ ξ, F r ξ) < ε := hLim.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr⟩ := hEventually.exists
  have hη : η r ∈ Ioc (0:ℝ) 1 := by
    constructor
    · dsimp only [η]; positivity
    · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg r))
  exact ⟨η r, hη, hb.mono' (hMeas r) (hMajor r), hr.le⟩

theorem flight_frame_time_split_sum (p a h j : ℕ) :
    ∃ m : ℕ, ∀ {A L : ℝ}, 0 ≤ A → 2 ≤ L →
    ∃ D ≥ (0:ℝ), ∃ S ≥ (2:ℝ), ∀ s ≥ S, ∀ B ≥ (0:ℝ), ∀ ε > (0:ℝ),
      ∃ η ∈ Set.Ioc (0:ℝ) 1, ∀ J : Space3 → ℂ,
      (∀ ξ, ‖J ξ‖ ≤ B/(1+‖ξ‖)^4) →
      (∀ ξ, ‖J ξ‖ ≤ A*(1+‖ξ‖)^p * (η + (s⁻¹)^(2*(j+1)))) →
      (∀ ξ, L ≤ flightFrameTimeWidth ξ →
        ‖J ξ‖ ≤ A*(1+‖ξ‖)^a * s^h * (η + ((flightFrameTimeWidth ξ)⁻¹)^m)) →
      ‖∫ ξ, J ξ‖ ≤ D * (s⁻¹)^j + ε := by
  let N := a+4+(p+4)*(h+j)
  let U (ξ : Space3) := 1 + ‖ξ‖
  let v (ξ : Space3) := (U ξ ^ 4)⁻¹
  have hU (ξ : Space3) : 0 < U ξ := by dsimp only [U]; positivity
  have hv (ξ : Space3) : 0 ≤ v ξ := inv_nonneg.mpr (pow_nonneg (hU ξ).le _)
  have hvInt : Integrable v := flight_frame_time_weight
  refine ⟨2*N, ?_⟩
  intro A L hA _
  let H := A * 2^N
  let S := max 2 ((2*L^2)^(p+4))
  have hH : 0 ≤ H := mul_nonneg hA (by positivity)
  have hS : 2 ≤ S := le_max_left _ _
  refine ⟨H * (∫ ξ, v ξ), mul_nonneg hH (integral_nonneg hv), S, hS, ?_⟩
  intro s hs B hB ε hε
  have hs₂ : 2 ≤ s := hS.trans hs
  have hs₀ : 0 < s := (by norm_num : (0:ℝ) < 2).trans_le hs₂
  have hs₁ : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs₂
  let c (ξ : Space3) := A * (U ξ ^ p + U ξ ^ a * s^h)
  let g (ξ : Space3) := (H * (s⁻¹)^j) * v ξ
  have hc : Measurable c := by unfold c U; fun_prop
  have hc₀ (ξ : Space3) : 0 ≤ c ξ := by dsimp only [c]; positivity
  have hg₀ (ξ : Space3) : 0 ≤ g ξ := by dsimp only [g]; positivity
  have hgInt : Integrable g := hvInt.const_mul _
  obtain ⟨η, hη, hClipInt, hClip⟩ :=
    timeSplitSum_clip (hvInt.const_mul B) hc (fun ξ => mul_nonneg hB (hv ξ)) hc₀ hε
  refine ⟨η, hη, fun J hDecay hLow hHigh => ?_⟩
  have hPrice (ξ : Space3) : ‖J ξ‖ ≤ g ξ + c ξ * η := by
    let W := U ξ
    let w := flightFrameTimeWidth ξ
    have hW := hU ξ
    have hη₀ := hη.1.le
    by_cases hLw : W^(p+4) ≤ s
    · have hPower : (s⁻¹)^(2*(j+1)) ≤ (s⁻¹)^(j+1) :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hs₀.le) (inv_le_one_of_one_le₀ hs₁) (by omega)
      have hLowPrice : W^p * (s⁻¹)^(2*(j+1)) ≤ (s⁻¹)^j / W^4 := by
        apply (le_div_iff₀ (pow_pos hW 4)).2
        calc
          _ = W^(p+4) * (s⁻¹)^(2*(j+1)) := by rw [pow_add]; ring
          _ ≤ s * (s⁻¹)^(j+1) := mul_le_mul hLw hPower (by positivity) hs₀.le
          _ = _ := by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hs₀.ne', one_mul]
      calc
        _ ≤ A*W^p * (η + (s⁻¹)^(2*(j+1))) := hLow ξ
        _ = A * (W^p * (s⁻¹)^(2*(j+1))) + A * W^p * η := by ring
        _ ≤ A * ((s⁻¹)^j / W^4) + A * W^p * η :=
          add_le_add_left (mul_le_mul_of_nonneg_left hLowPrice hA) _
        _ ≤ g ξ + c ξ * η := by
          have hExtra : 0 ≤ A * W^a * s^h * η := by positivity
          have hTwo : A ≤ H :=
            (mul_one A).symm.trans_le (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hA)
          have hCost := mul_le_mul_of_nonneg_right hTwo (show 0 ≤ (s⁻¹)^j * v ξ by positivity)
          dsimp only [g, c, v] at *
          change A * ((s⁻¹)^j / W^4) + A * W^p * η ≤
            (H * (s⁻¹)^j) * (W^4)⁻¹ + (A * (W^p + W^a * s^h)) * η
          rw [div_eq_mul_inv]
          nlinarith only [hExtra, hCost]
    · have hw₁ : 1 ≤ w := flightFrameTimeWidth.one ξ
      have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
      have hWidth : W ≤ 2*w^2 := by
        have hw₂ : ‖ξ‖ ≤ w^2 := (timeKernel_width_sq ξ).1
        have hone : 1 ≤ w^2 := one_le_pow₀ hw₁
        dsimp only [W, U]
        linarith only [hw₂, hone]
      have hReach : L ≤ w := by
        by_contra! hBelow
        have hUpper : W ≤ 2*L^2 := hWidth.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀.le hBelow.le 2) (by norm_num))
        exact hLw ((pow_le_pow_left₀ hW.le hUpper (p+4)).trans ((le_max_right _ _).trans hs))
      have hHighPrice := timeSplitSum_high p a h j hs₀ hw₀ hW hWidth (le_of_not_ge hLw)
      calc
        _ ≤ A*W^a * s^h * (η + (w⁻¹)^(2*N)) := hHigh ξ hReach
        _ = A * (W^a * s^h * (w⁻¹)^(2*N)) + A * W^a * s^h * η := by ring
        _ ≤ A * (2^N * (s⁻¹)^j / W^4) + A * W^a * s^h * η :=
          add_le_add_left (mul_le_mul_of_nonneg_left hHighPrice hA) _
        _ ≤ g ξ + c ξ * η := by
          have hExtra : 0 ≤ A * W^p * η := by positivity
          dsimp only [g, c, v, H]
          change A * (2^N * (s⁻¹)^j / W^4) + A * W^a * s^h * η ≤
            (A * 2^N * (s⁻¹)^j) * (W^4)⁻¹ + (A * (W^p + W^a * s^h)) * η
          rw [div_eq_mul_inv]
          nlinarith only [hExtra]
  have hDom (ξ : Space3) : ‖J ξ‖ ≤ g ξ + min (B * v ξ) (c ξ * η) := by
    rw [add_min]
    refine le_min ?_ (hPrice ξ)
    exact ((hDecay ξ).trans_eq (div_eq_mul_inv _ _)).trans (le_add_of_nonneg_left (hg₀ ξ))
  have hIntegral := norm_integral_le_of_norm_le (hgInt.add hClipInt) (.of_forall hDom)
  refine hIntegral.trans ?_
  change (∫ ξ, g ξ + min (B * v ξ) (c ξ * η)) ≤ _
  rw [integral_add hgInt hClipInt, integral_const_mul]
  convert add_le_add_left hClip ((H * (∫ ξ, v ξ)) * (s⁻¹)^j) using 1 <;> ring

end QG.Scalar.Fields
