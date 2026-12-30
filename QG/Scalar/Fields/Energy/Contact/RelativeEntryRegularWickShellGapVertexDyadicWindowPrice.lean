import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicFloors

/-! Explicit polynomial prices for the physical count cut and an uncut reference window. -/

noncomputable section

namespace QG.Scalar.Fields

/-- The logarithmic stage length and the physical count are bounded by
polynomials in the actual shifted dyadic radius. -/
theorem wickVertexDyadic_stagePrice {r j : ℝ} (hr : 1 ≤ r)
    (hj : 3 ≤ j) (hjMax : j ≤ 1 + Real.log (1+r)) :
    let ℓ := wickVertexDyadicStageLength j
    let m := ⌊r^2 * j^(-1/8 : ℝ)⌋₊
    1 ≤ ℓ ∧ ℓ ≤ 2*(1+r) ∧ (m : ℝ) ≤ r^2 := by
  intro ℓ m
  have hj₀ : 0 < j := by linarith
  have hLogJ : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hLogLog : 0 ≤ Real.log (1 + Real.log j) := Real.log_nonneg (by linarith)
  have hℓ : ℓ ≤ 1 + j := by
    unfold ℓ wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by linarith),
      Real.log_le_sub_one_of_pos hj₀]
  have hjr : j ≤ 1+r := hjMax.trans (by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)])
  have hPow : j^(-1/8 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine ⟨by unfold ℓ wickVertexDyadicStageLength; linarith, hℓ.trans (by linarith), ?_⟩
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_right (sq_nonneg r) hPow)

/-- The reference plateau is chosen above the whole output window. The
square-root prices of both caps grow at most quadratically in radius and
linearly in the input window. -/
theorem wickVertexDyadic_referencePrice {ħ r j D w : ℝ} (hħ : 0 < ħ)
    (hr : 1 ≤ r) (hj : 3 ≤ j) (hjMax : j ≤ 1 + Real.log (1+r))
    (hD : 0 ≤ D) (hw : 0 ≤ w) :
    let ℓ := wickVertexDyadicStageLength j
    let m := ⌊r^2 * j^(-1/8 : ℝ)⌋₊
    let e := ħ/(24*r*ℓ)
    let b := D + w/r
    let k := ⌈b/e⌉₊
    b < e*((k : ℝ)+2) ∧
      Real.sqrt ((2*m : ℕ)+1 : ℝ) + Real.sqrt ((k : ℝ)+1) ≤
        (4 + 48*(1+w)/ħ) * (1+r)^2 * (1+D) := by
  intro ℓ m e b k
  obtain ⟨hℓ, hℓr, hm⟩ := wickVertexDyadic_stagePrice hr hj hjMax
  change (m : ℝ) ≤ r^2 at hm
  have hr₀ : 0 < r := by linarith
  have he : 0 < e := by unfold e; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hbUp : b ≤ (1+w)*(1+D) := by
    have hDiv : w/r ≤ w := div_le_self hw hr
    unfold b
    nlinarith [mul_nonneg hw hD]
  have hRef : b < e*((k : ℝ)+2) := by
    have hCeil : b/e ≤ (k : ℝ) := Nat.le_ceil _
    exact (div_lt_iff₀ he).1 (lt_of_le_of_lt hCeil (by linarith)) |>.trans_eq (mul_comm _ _)
  refine ⟨hRef, ?_⟩
  have hBase : 1 ≤ (1+r)^2 * (1+D) := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have hc₁ : Real.sqrt ((2*m : ℕ)+1 : ℝ) ≤ 2 * (1+r)^2 * (1+D) := by
    refine (show Real.sqrt ((2*m : ℕ)+1 : ℝ) ≤ 2*(1+r) from ?_).trans ?_
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      push_cast
      nlinarith
    · have hR : 1+r ≤ (1+r)^2 := by nlinarith
      have hR' : (1+r)^2 ≤ (1+r)^2 * (1+D) :=
        le_mul_of_one_le_right (sq_nonneg _) (by linarith)
      nlinarith
  have hinv : e⁻¹ ≤ (48/ħ)*(1+r)^2 := by
    have h : 24*r*ℓ ≤ 48*(1+r)^2 := by
      calc
        _ ≤ 24*r*(2*(1+r)) := mul_le_mul_of_nonneg_left hℓr (by positivity)
        _ ≤ _ := by nlinarith
    unfold e
    rw [inv_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hħ.le
  have hc₂ : Real.sqrt ((k : ℝ)+1) ≤ (2 + 48*(1+w)/ħ) * (1+r)^2 * (1+D) := by
    have hC : (k : ℝ) < b/e+1 := Nat.ceil_lt_add_one (div_nonneg hb he.le)
    have hB : b/e ≤ (48*(1+w)/ħ)*(1+r)^2*(1+D) := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ ((1+w)*(1+D))*((48/ħ)*(1+r)^2) :=
          mul_le_mul hbUp hinv (inv_nonneg.mpr he.le) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (k : ℝ)+1 := Real.sqrt_le_iff.mpr ⟨by positivity, by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]⟩
      _ ≤ (48*(1+w)/ħ)*(1+r)^2*(1+D) + 2 := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (1+r)^2 by positivity) hD]
  linarith [hc₁, hc₂,
    show (2 * (1+r)^2 * (1+D)) + ((2 + 48*(1+w)/ħ) * (1+r)^2 * (1+D)) =
      (4 + 48*(1+w)/ħ) * (1+r)^2 * (1+D) by ring]

end QG.Scalar.Fields
