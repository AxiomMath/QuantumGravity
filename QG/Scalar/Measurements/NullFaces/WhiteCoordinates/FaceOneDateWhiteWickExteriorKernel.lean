import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlanePosition

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

/-- A mandatory integration order in the first position and optional
decay in the second, in the original physical chart. -/
theorem whiteWickPlanePosition_scaled_le (M : Plane → ℂ) (hM : ContDiff ℝ ∞ M)
    {ℓ B : ℝ} (hℓ : 0 < ℓ) (n m : ℕ)
    (hI : ∀ j ≤ n+m, Integrable (iteratedFDeriv ℝ j M) whiteWickPlaneVolume)
    (hB : ∀ j ≤ m, (∫ q : Plane, ‖iteratedFDeriv ℝ (n+j) M q‖ ∂whiteWickPlaneVolume) ≤
      B * ℓ^(n+j)) (x : Plane) :
    (‖x.1‖ / ℓ)^n * (max 1 (‖x.2‖ / ℓ))^m * ‖whiteWickPlanePosition M x‖ ≤
      (2*Real.pi)^(-3 : ℝ) * B := by
  let j := if ‖x.2‖ / ℓ ≤ 1 then 0 else m
  have hj : j ≤ m := by dsimp [j]; split <;> omega
  have h := (whiteWickPlanePosition_mul_pow_le M hM n j
    (fun l hl => hI l (hl.trans (Nat.add_le_add_left hj n))) x).trans
      (mul_le_mul_of_nonneg_left (hB j hj) (by positivity))
  have he : (max 1 (‖x.2‖ / ℓ))^m = (‖x.2‖ / ℓ)^j := by
    by_cases hx : ‖x.2‖ / ℓ ≤ 1
    · simp [j, hx]
    · simp [j, hx, max_eq_right (le_of_not_ge hx)]
  rw [he, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← pow_add,
    div_le_iff₀ (pow_pos hℓ _)]
  exact h.trans_eq (by ring)

/-- Exterior distance at each output is measured from the same original
supported position. This estimate needs no exterior gap on the second output. -/
theorem whiteWickPlanePosition_sumInput_tail (M : Plane → ℂ) (hM : ContDiff ℝ ∞ M)
    (hMI : Integrable M whiteWickPlaneVolume) {g : Space3 → ℂ} (hg : Integrable g)
    {ℓ R ρ B : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) (hρ : 0 < ρ) (hB₀ : 0 ≤ B)
    (hgR : ∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) (n m : ℕ)
    (hI : ∀ j ≤ n+m, Integrable (iteratedFDeriv ℝ j M) whiteWickPlaneVolume)
    (hB : ∀ j ≤ m, (∫ q : Plane, ‖iteratedFDeriv ℝ (n+j) M q‖ ∂whiteWickPlaneVolume) ≤
      B * ℓ^(n+j)) (x : Plane) (hx : ℓ*(R+ρ) ≤ ‖x.1‖) :
    ‖whiteWickPlanePosition (whiteWickSumInput (-ℓ) M g) x‖ ≤
      ((2*Real.pi)^(-3 : ℝ) * B /
        (((ρ / (R+ρ)) * (‖x.1‖ / ℓ))^n * ((max 1 (‖x.2‖ / ℓ)) / (1+R))^m)) *
          ∫ z, ‖g z‖ := by
  have hRρ : 0 < R + ρ := by linarith
  let Δ := ((ρ / (R+ρ)) * (‖x.1‖ / ℓ))^n * ((max 1 (‖x.2‖ / ℓ)) / (1+R))^m
  have hxpos : 0 < ‖x.1‖ := (mul_pos hℓ hRρ).trans_le hx
  have hOneR : 0 < 1+R := by linarith
  have hΔ : 0 < Δ :=
    mul_pos (pow_pos (mul_pos (div_pos hρ hRρ) (div_pos hxpos hℓ)) _)
      (pow_pos (div_pos (zero_lt_one.trans_le (le_max_left _ _)) hOneR) _)
  let C := (2*Real.pi)^(-3 : ℝ) * B / Δ
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by positivity) hB₀) hΔ.le
  rw [whiteWickPlanePosition_sumInput (-ℓ) M hg hMI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul C) ?_
  filter_upwards [hgR] with z hz
  by_cases hz' : R < ‖z‖
  · simp [hz hz']
  · have hs : ‖(-ℓ) • z‖ ≤ ℓ * R := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hℓ.le]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hz') hℓ.le
    let y : Plane := (x.1 - (-ℓ) • z, x.2 - (-ℓ) • z)
    have htri (u : Space3) : ‖u‖ ≤ ‖u-(-ℓ) • z‖ + ℓ*R := by
      have ht := norm_add_le (u-(-ℓ) • z) ((-ℓ) • z)
      rw [sub_add_cancel] at ht
      linarith
    have h₁ : (ρ/(R+ρ)) * (‖x.1‖/ℓ) ≤ ‖y.1‖/ℓ := by
      have hMon := mul_le_mul_of_nonneg_left hx hR
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hℓ, div_mul_eq_mul_div,
        div_le_iff₀ hRρ]
      change ρ * ‖x.1‖ ≤ ‖x.1-(-ℓ) • z‖ * (R+ρ)
      have hT := mul_le_mul_of_nonneg_right (htri x.1) hRρ.le
      nlinarith
    have h₂ : (max 1 (‖x.2‖ / ℓ)) / (1+R) ≤ max 1 (‖y.2‖ / ℓ) := by
      have hy1 : 1 ≤ max 1 (‖y.2‖ / ℓ) := le_max_left _ _
      have hy2 : ‖y.2‖ / ℓ ≤ max 1 (‖y.2‖ / ℓ) := le_max_right _ _
      rw [div_le_iff₀ hOneR]
      apply max_le
      · nlinarith
      · have ht : ‖x.2‖/ℓ ≤ ‖y.2‖/ℓ + R := by
          rw [div_le_iff₀ hℓ, add_mul, div_mul_cancel₀ _ hℓ.ne']
          simpa [y, mul_comm R] using htri x.2
        exact ht.trans (by nlinarith)
    have hP : Δ ≤ (‖y.1‖ / ℓ)^n * (max 1 (‖y.2‖ / ℓ))^m := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀
        (div_nonneg (zero_lt_one.trans_le (le_max_left _ _)).le hOneR.le) h₂ _)
        (by positivity) (by positivity)
    have hT := (mul_le_mul_of_nonneg_right hP (norm_nonneg (whiteWickPlanePosition M y))).trans
      (whiteWickPlanePosition_scaled_le M hM hℓ n m hI hB y)
    have hK : ‖whiteWickPlanePosition M y‖ ≤ C :=
      (le_div_iff₀ hΔ).mpr (by simpa only [mul_comm] using hT)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

end QG.Scalar.Laboratory
