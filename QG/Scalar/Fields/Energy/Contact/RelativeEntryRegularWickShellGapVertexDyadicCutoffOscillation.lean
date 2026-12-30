import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPowerPropagation

/-! Relative oscillation of the positive capped graph weights. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition

/-- The homogeneous graph weight can be capped prior to taking either
strong operator limit. The zero-energy point keeps its exact value. -/
def wickVertexDyadic_homogeneousCut (p L x : ℝ) : ℂ :=
  (min (|x|^p) L : ℝ)

theorem wickVertexDyadic_homogeneousCut_borel {p : ℝ} (hp : 0 ≤ p) (L : ℝ) :
    IsBoundedBorel (wickVertexDyadic_homogeneousCut p (max 0 L)) := by
  refine ⟨(Complex.continuous_ofReal.comp ((((Real.continuous_rpow_const hp).comp
    continuous_abs)).min continuous_const)).measurable, max 0 L, ?_⟩
  intro x
  rw [wickVertexDyadic_homogeneousCut, Complex.norm_real,
    Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _))]
  exact min_le_right _ _

private theorem wickVertexDyadic_natPow_oscillation {z : ℝ} (hz : 1 ≤ z) (q : ℕ) :
    z^q - 1 ≤ (q : ℝ) * (z - 1) * z^q := by
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hd : 0 ≤ z - 1 := sub_nonneg.mpr hz
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    have hPow : z^q ≤ z^q*z := le_mul_of_one_le_right (pow_nonneg hz₀ _) hz
    have hTerm : (z-1)*z^q ≤ (z-1)*(z^q*z) := mul_le_mul_of_nonneg_left hPow hd
    have hPrev : (q:ℝ)*(z-1)*z^q ≤ (q:ℝ)*(z-1)*(z^q*z) :=
      mul_le_mul_of_nonneg_left hPow (mul_nonneg (Nat.cast_nonneg _) hd)
    push_cast
    nlinarith only [ih, hTerm, hPrev]

/-- This bound is independent of the cap and requires only the ratio
of the upper and lower interval endpoints. -/
theorem wickVertexDyadic_capRatio {p a b L : ℝ} (hp : 0 ≤ p) (ha : 0 < a)
    (hab : a ≤ b) (hL : 0 < L) (q : ℕ) (hq : p ≤ (q : ℝ)) :
    let f (x : ℝ) := min (x^p) L
    f b / f a - 1 ≤ (q : ℝ) * ((b-a)/a) * (b/a)^q := by
  intro f
  have hb : 0 < b := ha.trans_le hab
  have hr : 1 ≤ b/a := (le_div_iff₀ ha).mpr (by simpa using hab)
  have hfa : 0 < f a := lt_min (Real.rpow_pos_of_pos ha _) hL
  have hfb : 0 < f b := lt_min (Real.rpow_pos_of_pos hb _) hL
  have hBase : f b / f a ≤ (b/a)^p := by
    by_cases hcap : L ≤ a^p
    · have ht : L ≤ b^p := hcap.trans (Real.rpow_le_rpow ha.le hab hp)
      change min (b^p) L / min (a^p) L ≤ _
      rw [min_eq_right ht, min_eq_right hcap, div_self hL.ne']
      exact Real.one_le_rpow hr hp
    · change min (b^p) L / min (a^p) L ≤ _
      rw [min_eq_left (le_of_not_ge hcap), Real.div_rpow hb.le ha.le]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ha.le _)
  have hExp : (b/a)^p ≤ (b/a)^q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr hq
  have hRel : b/a - 1 = (b-a)/a := by field_simp
  rw [← hRel]
  exact (sub_le_sub_right (hBase.trans hExp) _).trans (wickVertexDyadic_natPow_oscillation hr q)

/-- Scalar bounds on the two intervals, for any increasing positive weight
with a fixed relative oscillation between their common endpoints. -/
theorem wickVertexDyadic_oscillation_bounds {f : ℝ → ℝ} {a b η x : ℝ}
    (hMono : MonotoneOn f (Icc a b)) (hx : x ∈ Icc a b)
    (hPos : 0 < f a) (hη : f b / f a - 1 ≤ η) :
    ‖(f x : ℂ) - (f a : ℂ)‖ ≤ f a * η ∧
    ‖(f a : ℂ) * ((f x)⁻¹ : ℝ) - 1‖ ≤ η ∧
    ‖((f x)⁻¹ : ℝ)‖ ≤ (f a)⁻¹ := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hax := hMono ⟨le_rfl, hab⟩ hx hx.1
  have hxb := hMono hx ⟨hab, le_rfl⟩ hx.2
  have hPx := hPos.trans_le hax
  have hDelta : f x - f a ≤ f a * η := by
    have hMul := (div_le_iff₀ hPos).mp (show f b / f a ≤ η+1 by linarith)
    linarith
  have hInv : (f x)⁻¹ ≤ (f a)⁻¹ := inv_anti₀ hPos hax
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hax)]
    exact hDelta
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos]
    · have hRel : -(f a * (f x)⁻¹ - 1) = (f x - f a) / f x := by field_simp; ring
      rw [hRel]
      apply (div_le_iff₀ hPx).mpr
      have hη₀ : 0 ≤ η := by
        have hDiff := sub_nonneg.mpr hax
        by_contra hNeg
        have hProd := mul_neg_of_pos_of_neg hPos (lt_of_not_ge hNeg)
        linarith
      exact hDelta.trans (by nlinarith only [hax, hη₀])
    · have h := mul_le_mul_of_nonneg_right hax (inv_nonneg.mpr hPx.le)
      rw [mul_inv_cancel₀ hPx.ne'] at h
      exact sub_nonpos.mpr h
  · rwa [Real.norm_of_nonneg (inv_nonneg.mpr hPx.le)]

end QG.Scalar.Fields
