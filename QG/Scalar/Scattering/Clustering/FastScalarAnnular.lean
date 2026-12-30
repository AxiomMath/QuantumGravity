import QG.Scalar.Scattering.Clustering.FastScalarSplit

/-! Bounds for the shear and gap coefficients of the incoming scalar branch. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Fields

open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

/-- With the tensor daughter and scalar parent on a fixed annulus, both
opening coefficients are bounded by the inverse square root of the scalar
daughter's momentum. The gap coefficient uses totalized division at zero gap. -/
theorem fastScalar_annular (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ z : Space3 × Space3,
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.1 + z.2‖ ∈ Set.Icc δ R → z.2 ≠ 0 →
      ∀ i j : Axis,
        let P := rarePairPrefactor c z i j
        let S := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
        ‖P / S‖ ≤ C / Real.sqrt ‖z.2‖ ∧
          ‖P * (1 / (rareSplitGap z : ℂ) - 1 / S)‖ ≤ C / Real.sqrt ‖z.2‖ := by
  obtain ⟨A, hA, hPrice⟩ := fastScalar_split_price c
  let B : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let K := |-c.kappa * Real.sqrt c.hbar| / B
  let CShear := K * (2 * R^2) / (δ * δ)
  let KGap := A * R / (δ * Real.sqrt δ) / c.hbar
  let CGap := KGap * Real.sqrt (2 * R)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := div_nonneg (abs_nonneg _) hB.le
  have hKGap : 0 ≤ KGap :=
    div_nonneg (div_nonneg (mul_nonneg hA.le hR.le) (by positivity)) c.quantum.le
  have hCShear : 0 ≤ CShear := by dsimp only [CShear]; positivity
  refine ⟨max CShear CGap, hCShear.trans (le_max_left _ _), ?_⟩
  intro z hz hw hz₂ i j P S
  let r := ‖z.1‖
  let v := ‖z.2‖
  let w := ‖z.1 + z.2‖
  let s := r + v + w
  let Q := TTproject z.1 (Matrix.of fun a b => (z.1 + z.2) a * (z.1 + z.2) b) i j
  have hr : 0 < r := hδ.trans_le hz.1
  have hv : 0 < v := norm_pos_iff.mpr hz₂
  have hwPos : 0 < w := hδ.trans_le hw.1
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsδ : δ ≤ s := hz.1.trans (by dsimp only [s]; linarith [hv.le, hwPos.le])
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hk := norm_pos_iff.mp hr
  have hl := norm_pos_iff.mp hwPos
  have hRoot : δ * Real.sqrt v ≤ Real.sqrt (r * v * w) := by
    rw [Real.sqrt_mul (mul_nonneg hr.le hv.le), Real.sqrt_mul hr.le]
    calc
      δ * Real.sqrt v = (Real.sqrt δ * Real.sqrt δ) * Real.sqrt v := by
        rw [Real.mul_self_sqrt hδ.le]
      _ ≤ (Real.sqrt r * Real.sqrt w) * Real.sqrt v := by
        gcongr <;> first | exact hz.1 | exact hw.1
      _ = _ := by ring
  have hQ : |Q| ≤ 2 * R^2 :=
    (rare_tt_abs_le z.1 (z.1 + z.2) hk i j).trans (by gcongr; exact hw.2)
  have hShear : ‖P / S‖ ≤ max CShear CGap / Real.sqrt v := by
    have hNorm : ‖P / S‖ = K * |Q| / (Real.sqrt (r * v * w) * s) := by
      rw [norm_div]
      change ‖(((-c.kappa * Real.sqrt c.hbar * Q) /
        (B * Real.sqrt (r * v * w)) : ℝ) : ℂ)‖ / ‖(s : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hs.le,
        abs_div, abs_mul, abs_of_nonneg (mul_nonneg hB.le (Real.sqrt_nonneg _))]
      simp only [K, div_eq_mul_inv, mul_inv_rev]
      ring
    calc
      _ = K * |Q| / (Real.sqrt (r * v * w) * s) := hNorm
      _ ≤ K * (2 * R^2) / (δ * Real.sqrt v * δ) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hQ hK) (by positivity)
        exact mul_le_mul hRoot hsδ hδ.le (Real.sqrt_nonneg _)
      _ = CShear / Real.sqrt v := by
        simp only [CShear, div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  refine ⟨hShear, ?_⟩
  by_cases hZero : rareSplitGap z = 0
  · simpa only [hZero, Complex.ofReal_zero, div_zero, zero_sub, mul_neg, norm_neg,
      div_eq_mul_inv, one_mul, inv_zero] using hShear
  have hGap : (rareSplitGap z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZero
  have hHbar : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  have hFactor : 1 - r / s - (v - w) / s = 2 * w / s := by
    field_simp [hs.ne']
    dsimp only [s]
    ring
  have hNumerator : ((2 * w : ℝ) : ℂ) = S - (rareSplitGap z : ℂ) := by
    change ((2 * w : ℝ) : ℂ) = ((r + v + w : ℝ) : ℂ) - ((r + v - w : ℝ) : ℂ)
    push_cast
    ring
  have hCoefficient : P * (1 / (rareSplitGap z : ℂ) - 1 / S) =
      (rareReturn_scalarSplitVertex c z i j / (rareSplitGap z : ℂ)) / (c.hbar : ℂ) := by
    change _ = (((c.hbar : ℂ) * P) * ((1 - r / s - (v - w) / s : ℝ) : ℂ)) /
      (rareSplitGap z : ℂ) / (c.hbar : ℂ)
    rw [hFactor, Complex.ofReal_div, hNumerator]
    change _ = (((c.hbar : ℂ) * P) * ((S - (rareSplitGap z : ℂ)) / S)) /
      (rareSplitGap z : ℂ) / (c.hbar : ℂ)
    field_simp [hS, hGap, hHbar]
  have hBound : ‖P * (1 / (rareSplitGap z : ℂ) - 1 / S)‖ ≤ KGap := by
    rw [hCoefficient, norm_div, Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
    apply div_le_div_of_nonneg_right _ c.quantum.le
    exact (hPrice z hk hz₂ hl i j).2.trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hw.2 hA.le) (by positivity)
      (mul_le_mul hz.1 (Real.sqrt_le_sqrt hz.1) (Real.sqrt_nonneg _) hr.le))
  have hvUpper : v ≤ 2 * R := by
    calc
      v = ‖(z.1 + z.2) - z.1‖ := by rw [add_sub_cancel_left]
      _ ≤ w + r := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hw.2, hz.2]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hv)).2
  calc
    _ ≤ KGap * Real.sqrt (2 * R) := mul_le_mul hBound (Real.sqrt_le_sqrt hvUpper)
      (Real.sqrt_nonneg _) hKGap
    _ ≤ max CShear CGap := le_max_right _ _

end QG.Scalar.Scattering
