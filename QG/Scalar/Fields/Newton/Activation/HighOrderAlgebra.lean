import QG.Scalar.Fields.Newton.Readings.HighExpansion

/-! Algebraic operations on fixed-order bounds for the displaced operators. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

variable {I : Set ℝ} {L : ℕ → ℝ} {k l : ℕ}

private theorem high_order_radius_nonneg {G : Spectrum completedHilbert} {R : ℝ}
    (h : (G = E ∧ 1 ≤ R) ∨ (G = J ∧ R = 1)) : 0 ≤ R :=
  zero_le_one.trans (h.elim (fun hE => hE.2) (fun hJ => hJ.2.ge))

namespace HighOrder

/-- Compose the graph losses and add the powers of the scaled radius. -/
theorem mul {A B : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) (hB : HighOrder c I L l B)
    (hL : Tendsto L atTop atTop) : HighOrder c I L (k+l) (fun n s => A n s * B n s) := by
  intro m
  obtain ⟨bA, hAm⟩ := hA m
  obtain ⟨bB, hBb⟩ := hB bA
  refine ⟨bB, ?_⟩
  intro ξ hξ
  filter_upwards [hAm (ξ/2) (half_pos hξ), hBb (ξ/2) (half_pos hξ),
    hL.eventually_gt_atTop 0] with n hAn hBn hn
  intro s hs G R hG hR D v hv
  have h := hAn s hs G R hG hR (B n s v) (hBn s hs G R hG hR v hv)
  let x := (L n)⁻¹ * Real.sqrt R
  have hPrice :
      (L n)^(ξ/2) * x^k * ((L n)^(ξ/2) * x^l * D) = (L n)^ξ * x^(k+l) * D := by
    calc
      _ = ((L n)^(ξ/2) * (L n)^(ξ/2)) * (x^k * x^l) * D := by ring
      _ = _ := by rw [← Real.rpow_add hn, add_halves, pow_add]
  rw [← hPrice]
  exact h

theorem add {A B : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) (hB : HighOrder c I L k B)
    (hL : Tendsto L atTop atTop) : HighOrder c I L k (fun n s => A n s + B n s) := by
  intro m
  obtain ⟨bA, hAm⟩ := hA m
  obtain ⟨bB, hBm⟩ := hB m
  refine ⟨max bA bB, ?_⟩
  intro ξ hξ
  have hHalf := half_pos hξ
  filter_upwards [hAm (ξ/2) hHalf, hBm (ξ/2) hHalf, hL.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hHalf).comp hL).eventually_ge_atTop 2] with n hAn hBn hn hTwo
  intro s hs G R hG hR D v hv
  have h := (hAn s hs G R hG hR v (hv.lower (le_max_left _ _))).add
    (hBn s hs G R hG hR v (hv.lower (le_max_right _ _)))
  have hD := (norm_nonneg _).trans hv.norm
  let x := (L n)⁻¹ * Real.sqrt R
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  change 2 ≤ (L n)^(ξ/2) at hTwo
  have hPrice : 2 * (L n)^(ξ/2) ≤ (L n)^ξ :=
    (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hn.le _)).trans_eq
      (by rw [← Real.rpow_add hn, add_halves])
  refine h.mono (high_order_radius_nonneg hG) ?_
  calc
    _ = (2 * (L n)^(ξ/2)) * x^k * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice (pow_nonneg hx _)) hD

theorem neg {A : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) : HighOrder c I L k (fun n s => -A n s) := by
  intro m
  obtain ⟨b, hAm⟩ := hA m
  refine ⟨b, ?_⟩
  intro ξ hξ
  filter_upwards [hAm ξ hξ] with n hn
  intro s hs G R hG hR D v hv
  simpa only [norm_neg, norm_one, one_mul, neg_one_smul, LinearMap.neg_apply, Submodule.coe_neg]
    using (hn s hs G R hG hR v hv).smul (-1 : ℂ)

theorem sub {A B : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) (hB : HighOrder c I L k B)
    (hL : Tendsto L atTop atTop) : HighOrder c I L k (fun n s => A n s - B n s) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg hL

/-- The full radius range gives a scaled radius at most one eventually. -/
theorem lower {A : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) (hlk : l ≤ k) (hL : Tendsto L atTop atTop) :
    HighOrder c I L l A := by
  intro m
  obtain ⟨b, hAm⟩ := hA m
  refine ⟨b, ?_⟩
  intro ξ hξ
  filter_upwards [hAm ξ hξ, hL.eventually_ge_atTop 1] with n hn hOne
  intro s hs G R hG hR D v hv
  have hLpos := zero_lt_one.trans_le hOne
  let x := (L n)⁻¹ * Real.sqrt R
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hxOne : x ≤ 1 := by
    dsimp only [x]
    rw [inv_mul_le_iff₀ hLpos, mul_one, Real.sqrt_le_left hLpos.le, ← Real.rpow_two]
    exact hR.trans (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num))
  refine (hn s hs G R hG hR v hv).mono (high_order_radius_nonneg hG) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hxOne hlk) (Real.rpow_nonneg hLpos.le _))
    ((norm_nonneg _).trans hv.norm)

/-- A real multiplier with subpower growth preserves the order. -/
theorem smul {A : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A) {a : ℕ → ℝ → ℝ}
    (hPrice : ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |a n s| ≤ (L n)^ξ)
    (hL : Tendsto L atTop atTop) : HighOrder c I L k (fun n s => (a n s : ℂ) • A n s) := by
  intro m
  obtain ⟨b, hAm⟩ := hA m
  refine ⟨b, ?_⟩
  intro ξ hξ
  have hHalf := half_pos hξ
  filter_upwards [hAm (ξ/2) hHalf, hPrice (ξ/2) hHalf, hL.eventually_gt_atTop 0]
    with n hn hPay hPos
  intro s hs G R hG hR D v hv
  have h := (hn s hs G R hG hR v hv).smul (a n s : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have hD := (norm_nonneg _).trans hv.norm
  let x := (L n)⁻¹ * Real.sqrt R
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  refine h.mono (high_order_radius_nonneg hG) ?_
  calc
    _ ≤ (L n)^(ξ/2) * ((L n)^(ξ/2) * x^k * D) :=
      mul_le_mul_of_nonneg_right (hPay s hs)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hPos.le _) (pow_nonneg hx _)) hD)
    _ = ((L n)^(ξ/2) * (L n)^(ξ/2)) * x^k * D := by ring
    _ = _ := by rw [← Real.rpow_add hPos, add_halves]

theorem congr {A B : ℕ → ℝ → EndJ} (hA : HighOrder c I L k A)
    (hEq : ∀ᶠ n in atTop, ∀ s ∈ I, A n s = B n s) : HighOrder c I L k B := by
  intro m
  obtain ⟨b, hAm⟩ := hA m
  refine ⟨b, ?_⟩
  intro ξ hξ
  filter_upwards [hAm ξ hξ, hEq] with n hn h
  intro s hs G R hG hR D v hv
  rw [← h s hs]
  exact hn s hs G R hG hR v hv

theorem one (hL : Tendsto L atTop atTop) : HighOrder c I L 0 (fun _ _ => 1) := by
  intro m
  refine ⟨m, ?_⟩
  intro ξ hξ
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  intro s hs G R hG hR D v hv
  rw [pow_zero, mul_one]
  exact hv.mono (high_order_radius_nonneg hG)
    (le_mul_of_one_le_left ((norm_nonneg _).trans hv.norm) (Real.one_le_rpow hn hξ.le))

theorem zero (hL : Tendsto L atTop atTop) : HighOrder c I L k (fun _ _ => 0) := by
  intro m
  refine ⟨0, ?_⟩
  intro ξ hξ
  filter_upwards [hL.eventually_ge_atTop 0] with n hn
  intro s hs G R hG hR D v hv
  have hD := (norm_nonneg _).trans hv.norm
  exact (HighBall.zero G m R).mono (high_order_radius_nonneg hG) (by positivity)

end HighOrder

end QG.Scalar.Fields
