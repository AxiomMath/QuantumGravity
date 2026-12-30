import QG.Boson.WeightedPair.Radial
import QG.Boson.LabelBounds
import QG.Boson.PlaneSquare.Geometry

/-! A separable square majorant on the momentum plane. -/

noncomputable section
open MeasureTheory
namespace QG.Boson
open ScalarModel

/-- The symbol after multiplying the two output legs by their removal weights. -/
def removedSymbol (K : Shell 3 → ℂ) (k : Shell 3) : ℂ :=
  K k * removalWeight (k 1) * removalWeight (k 2)

theorem measurable_removedSymbol {K : Shell 3 → ℂ} (hK : Measurable K) :
    Measurable (removedSymbol K) :=
  (hK.mul (measurable_removalWeight.comp (measurable_pi_apply 1)).complex_ofReal).mul
    (measurable_removalWeight.comp (measurable_pi_apply 2)).complex_ofReal

/-- The first-leg factor in the weighted Bessel estimate. -/
def weightedPairKernel (a : Component) (K : Shell 3 → ℂ) (f : Amp)
    (p : Space3 × Space3) : ℂ :=
  K ![-p.1 - p.2, p.1, p.2] * f (-p.1 - p.2) a * removalWeight p.1 * removalWeight p.2

namespace WeightedPair

private theorem labelWeight_zero (k : Space3) :
    labelWeight 0 k = 1 + ‖k‖ ^ (-3 / 4 : ℝ) := by
  simp [labelWeight]

private theorem norm_weighted (f : Amp) (a : Component) (k : Space3) :
    ‖weightAmp (labelWeight 0) f k a‖ = labelWeight 0 k * ‖f k a‖ := by
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg]
  rw [labelWeight_zero]
  positivity

private theorem ordered_output_bound (C : ℝ) (hC : 0 ≤ C) (L : ℝ)
    (x y z : Space3) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hz : 0 < ‖z‖)
    (hxy : ‖x‖ ≤ ‖y‖) (hy₂ : ‖y‖ ≤ 2) (hzy : ‖z‖ ≤ 2 * ‖y‖)
    (hL : L ≤ C / ‖y‖) :
    L * removalWeight x * removalWeight y ≤ (18 * C) * radialPair x * labelWeight 0 z := by
  have hb := ordered_radius_bound hC hx hy hz hxy hy₂ hzy hL
  rw [radialPair, ite_eq_left (hxy.trans hy₂), labelWeight_zero]
  exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem weightedPairKernel_sq_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    {K : Shell 3 → ℂ} (hK : ∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i))
    (f : Amp) (a : Component) (p : Space3 × Space3) :
    ‖weightedPairKernel a K f p‖ ^ 2 ≤ (18 * C) ^ 2 *
      (radialPair p.1 ^ 2 * ‖weightAmp (labelWeight 0) f (-p.1 - p.2) a‖ ^ 2 +
       radialPair p.2 ^ 2 * ‖weightAmp (labelWeight 0) f (-p.1 - p.2) a‖ ^ 2) := by
  let z := -p.1 - p.2
  let k : Shell 3 := ![z, p.1, p.2]
  by_cases hw : K k = 0
  · have he : weightedPairKernel a K f p = 0 := by
      change K k * f z a * removalWeight p.1 * removalWeight p.2 = 0
      simp [hw]
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have hz : 0 < ‖z‖ := (shellMajorant_support hw (hK k 0)).1
  have hx : 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ 2 ∧ ‖K k‖ ≤ C / ‖p.1‖ :=
    shellMajorant_support hw (hK k 1)
  have hy : 0 < ‖p.2‖ ∧ ‖p.2‖ ≤ 2 ∧ ‖K k‖ ≤ C / ‖p.2‖ :=
    shellMajorant_support hw (hK k 2)
  have htri : ‖z‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    simpa only [norm_neg] using norm_sub_le (-p.1) p.2
  have hnorm : ‖weightedPairKernel a K f p‖ =
      (‖K k‖ * removalWeight p.1 * removalWeight p.2) * ‖f z a‖ := by
    change ‖K k * f z a * removalWeight p.1 * removalWeight p.2‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (removalWeight_nonneg _)]
    ring
  have hsquare (x : Space3)
      (hx : ‖K k‖ * removalWeight p.1 * removalWeight p.2 ≤
        (18 * C) * radialPair x * labelWeight 0 z) :
      ‖weightedPairKernel a K f p‖ ^ 2 ≤
        (18 * C) ^ 2 * (radialPair x ^ 2 * ‖weightAmp (labelWeight 0) f z a‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hx (norm_nonneg (f z a))
    rw [← hnorm, mul_assoc ((18 * C) * radialPair x), ← norm_weighted] at hmul
    exact (pow_le_pow_left₀ (norm_nonneg _) hmul 2).trans_eq (by ring)
  rcases le_total ‖p.1‖ ‖p.2‖ with ho | ho
  · have hb := ordered_output_bound C hC ‖K k‖ p.1 p.2 z
      hx.1 hy.1 hz ho hy.2.1 (htri.trans (by linarith)) hy.2.2
    exact (hsquare p.1 hb).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · have hb := ordered_output_bound C hC ‖K k‖ p.2 p.1 z
      hy.1 hx.1 hz ho hx.2.1 (htri.trans (by linarith)) hx.2.2
    rw [mul_right_comm] at hb
    exact (hsquare p.2 hb).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

end WeightedPair
end QG.Boson
