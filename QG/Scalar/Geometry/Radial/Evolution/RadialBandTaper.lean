import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDyadicCutoffs

/-! Smooth Fourier cutoffs for the signed radial energy estimate. -/

noncomputable section
open Set Metric
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel

open private exists_transition_derivative_bounds from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDyadicCutoffs

private def radialUpperProfile (x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - 1) / 3)

/-- The upper taper keeps the inner ball and vanishes beyond twice
its radius. The squared norm makes the symbol smooth at zero. -/
def radialUpperTaper (b : ℝ) (k : Space3) : ℝ := radialUpperProfile (‖k‖ / b)

/-- The two-sided taper uses the same transition at the lower edge.
It equals one between twice the lower radius and the upper radius. -/
def radialBandTaper (a b : ℝ) (k : Space3) : ℝ :=
  (1 - radialUpperTaper a k) * radialUpperTaper b k

theorem radialUpperTaper_smooth (b : ℝ) : ContDiff ℝ ∞ (radialUpperTaper b) := by
  have h : radialUpperTaper b = fun k : Space3 =>
      1 - Real.smoothTransition ((‖k‖ ^ 2 / b ^ 2 - 1) / 3) := by
    funext k
    simp only [radialUpperTaper, radialUpperProfile, div_pow]
  rw [h]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_norm_sq ℝ).div_const _).sub contDiff_const).div_const _))

private theorem radialUpperProfile_mem (x : ℝ) : radialUpperProfile x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem radialUpperTaper_mem (b : ℝ) (k : Space3) : radialUpperTaper b k ∈ Icc (0 : ℝ) 1 :=
  radialUpperProfile_mem _

private theorem radialUpperProfile_one {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    radialUpperProfile x = 1 := by
  unfold radialUpperProfile
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), sub_zero]

private theorem radialUpperProfile_zero {x : ℝ} (h : 2 ≤ x) : radialUpperProfile x = 0 := by
  unfold radialUpperProfile
  rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self]

theorem radialUpperTaper_one {b : ℝ} (hb : 0 < b) {k : Space3} (hk : ‖k‖ ≤ b) :
    radialUpperTaper b k = 1 :=
  radialUpperProfile_one (div_nonneg (norm_nonneg _) hb.le)
    ((div_le_iff₀ hb).mpr (by simpa only [one_mul] using hk))

theorem radialUpperTaper_zero {b : ℝ} (hb : 0 < b) {k : Space3} (hk : 2*b ≤ ‖k‖) :
    radialUpperTaper b k = 0 := radialUpperProfile_zero ((le_div_iff₀ hb).mpr hk)

theorem radialBandTaper_smooth (a b : ℝ) : ContDiff ℝ ∞ (radialBandTaper a b) :=
  (contDiff_const.sub (radialUpperTaper_smooth a)).mul (radialUpperTaper_smooth b)

theorem radialBandTaper_mem (a b : ℝ) (k : Space3) : radialBandTaper a b k ∈ Icc (0 : ℝ) 1 := by
  have ha := radialUpperTaper_mem a k
  have hb := radialUpperTaper_mem b k
  refine ⟨mul_nonneg (sub_nonneg.mpr ha.2) hb.1, ?_⟩
  exact (mul_le_of_le_one_left hb.1 (sub_le_self _ ha.1)).trans hb.2

theorem radialBandTaper_zero_low {a : ℝ} (ha : 0 < a) (b : ℝ) {k : Space3} (hk : ‖k‖ ≤ a) :
    radialBandTaper a b k = 0 := by
  rw [radialBandTaper, radialUpperTaper_one ha hk, sub_self, zero_mul]

theorem radialBandTaper_zero_high (a : ℝ) {b : ℝ} (hb : 0 < b) {k : Space3} (hk : 2*b ≤ ‖k‖) :
    radialBandTaper a b k = 0 := by
  rw [radialBandTaper, radialUpperTaper_zero hb hk, mul_zero]

theorem radialBandTaper_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : Space3}
    (hl : 2*a ≤ ‖k‖) (hr : ‖k‖ ≤ b) : radialBandTaper a b k = 1 := by
  rw [radialBandTaper, radialUpperTaper_zero ha hl, radialUpperTaper_one hb hr, sub_zero, one_mul]

private theorem radialUpperProfile_difference :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x * |radialUpperProfile x - radialUpperProfile y| ≤ C * |x-y| := by
  obtain ⟨K, hK, hDer⟩ := exists_transition_derivative_bounds
  have hLip (x y : ℝ) :
      |Real.smoothTransition x - Real.smoothTransition y| ≤ K * |x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.smoothTransition) (f' := deriv Real.smoothTransition)
        (fun s _ => ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable
          (by norm_num) s).hasDerivAt.hasDerivWithinAt)
        (fun s _ => (hDer s).1) (mem_univ y) (mem_univ x)
  let C := 2 + 16*K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  have hRange : |radialUpperProfile x - radialUpperProfile y| ≤ 1 := by
    have h₁ := radialUpperProfile_mem x
    have h₂ := radialUpperProfile_mem y
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have hFar (hd : x ≤ 2 * |x-y|) :
      x * |radialUpperProfile x - radialUpperProfile y| ≤ C * |x-y| := by
    have h2 : (2 : ℝ) ≤ C := by dsimp [C]; linarith
    exact ((mul_le_mul_of_nonneg_left hRange hx).trans (by simpa only [mul_one] using hd)).trans
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  by_cases hx4 : x ≤ 4
  · by_cases hy4 : y ≤ 4
    · have hDiff := hLip ((y^2-1)/3) ((x^2-1)/3)
      have hId : (y^2-1)/3 - (x^2-1)/3 = (-(x-y)) * ((x+y)/3) := by ring
      rw [hId, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x+y)/3)] at hDiff
      have he : radialUpperProfile x - radialUpperProfile y =
          Real.smoothTransition ((y^2-1)/3) - Real.smoothTransition ((x^2-1)/3) := by
        dsimp [radialUpperProfile]
        ring
      have hc : x * (K * ((x+y)/3)) ≤ C := by
        dsimp [C]
        calc
          _ ≤ 4 * (K * (8/3)) := mul_le_mul hx4
            (mul_le_mul_of_nonneg_left (by linarith) hK.le) (by positivity) (by norm_num)
          _ ≤ _ := by linarith
      calc
        _ ≤ x * (K * (|x-y| * ((x+y)/3))) := mul_le_mul_of_nonneg_left (he.symm ▸ hDiff) hx
        _ = (x * (K * ((x+y)/3))) * |x-y| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    · by_cases h2 : 2 ≤ x
      · rw [radialUpperProfile_zero h2, radialUpperProfile_zero (by linarith : 2 ≤ y)]
        simp only [sub_self, abs_zero, mul_zero]
        positivity
      · apply hFar
        rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
        linarith
  · by_cases h2 : 2 ≤ y
    · rw [radialUpperProfile_zero (by linarith : 2 ≤ x), radialUpperProfile_zero h2]
      simp only [sub_self, abs_zero, mul_zero]
      positivity
    · apply hFar
      rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith

private theorem radialUpperTaper_difference_one :
    ∃ C > (0 : ℝ), ∀ b : ℝ, 0 < b → ∀ k l : Space3,
      ‖k‖ * |radialUpperTaper b k - radialUpperTaper b l| ≤ C * ‖k-l‖ := by
  obtain ⟨C, hC, h⟩ := radialUpperProfile_difference
  refine ⟨C, hC, fun b hb k l => ?_⟩
  have hh := h (‖k‖/b) (‖l‖/b)
    (div_nonneg (norm_nonneg _) hb.le) (div_nonneg (norm_nonneg _) hb.le)
  rw [← sub_div, abs_div, abs_of_pos hb, div_mul_eq_mul_div, ← mul_div_assoc] at hh
  exact ((div_le_div_iff_of_pos_right hb).mp hh).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le k l) hC.le)

/-- The upper-edge commutator symbol pays a derivative on either factor
by one derivative of the coefficient, uniformly in the radius. -/
theorem radialUpperTaper_difference_weighted :
    ∃ C > (0 : ℝ), ∀ b : ℝ, 0 < b → ∀ k l : Space3,
      ‖k‖ * |radialUpperTaper b k - radialUpperTaper b l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |radialUpperTaper b k - radialUpperTaper b l| ≤ C * ‖k-l‖ := by
  obtain ⟨C, hC, h⟩ := radialUpperTaper_difference_one
  exact ⟨C, hC, fun b hb k l => ⟨h b hb k l,
    by simpa only [abs_sub_comm (radialUpperTaper b l), norm_sub_rev l k] using h b hb l k⟩⟩

/-- The same estimate holds with both taper edges present. The
coefficient is independent of the infrared and ultraviolet radii. -/
theorem radialBandTaper_difference_weighted :
    ∃ C > (0 : ℝ), ∀ a b : ℝ, 0 < a → 0 < b → ∀ k l : Space3,
      ‖k‖ * |radialBandTaper a b k - radialBandTaper a b l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |radialBandTaper a b k - radialBandTaper a b l| ≤ C * ‖k-l‖ := by
  obtain ⟨C, hC, h⟩ := radialUpperTaper_difference_one
  have hOne (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k l : Space3) :
      ‖k‖ * |radialBandTaper a b k - radialBandTaper a b l| ≤ (2*C) * ‖k-l‖ := by
    let p := radialUpperTaper a
    let q := radialUpperTaper b
    have he : radialBandTaper a b k - radialBandTaper a b l =
        (p l - p k) * q k + (1 - p l) * (q k - q l) := by
      dsimp only [radialBandTaper, p, q]
      ring
    have hp : |1 - p l| ≤ 1 := by
      have hl := radialUpperTaper_mem a l
      rw [abs_of_nonneg (sub_nonneg.mpr hl.2)]
      exact sub_le_self _ hl.1
    have hq : |q k| ≤ 1 := by
      have hk := radialUpperTaper_mem b k
      exact (abs_of_nonneg hk.1).trans_le hk.2
    have habs : |radialBandTaper a b k - radialBandTaper a b l| ≤
        |p k - p l| + |q k - q l| := by
      rw [he]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_sub_comm (p l) (p k)]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) hq)
        (mul_le_of_le_one_left (abs_nonneg _) hp)
    calc
      _ ≤ ‖k‖ * (|p k - p l| + |q k - q l|) :=
        mul_le_mul_of_nonneg_left habs (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_add, mul_assoc, two_mul]
        exact add_le_add (h a ha k l) (h b hb k l)
  exact ⟨2*C, by positivity, fun a b ha hb k l => ⟨hOne a b ha hb k l,
    by simpa only [abs_sub_comm (radialBandTaper a b l), norm_sub_rev l k] using
      hOne a b ha hb l k⟩⟩

end QG.Scalar.Geometry
