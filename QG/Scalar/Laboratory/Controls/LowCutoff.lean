import QG.Canonical.InstalledSupply
import QG.Boson.LegActions
import QG.Scalar.Geometry.Normalization.Vacuum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The low supply cutoff and its weighted tail at the physical dilation. -/

noncomputable section
open MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory
open ScalarModel Boson Canonical.InstalledSupply

variable {c : Constants} (x : Realized c)

/-- A smooth multiplier with exactly the installed low plane's two thresholds. -/
def lowCutoff (t : ℝ) : ℝ := Real.smoothTransition ((lowEdge x - t) / (lowEdge x / 2))

theorem lowCutoff_spec : (∀ n : ℕ, ContDiff ℝ n (lowCutoff x)) ∧
    (∀ t, lowCutoff x t ∈ Set.Icc 0 1) ∧
    (∀ t, t ≤ lowEdge x / 2 → lowCutoff x t = 1) ∧
    (∀ t, lowEdge x ≤ t → lowCutoff x t = 0) := by
  have hE : 0 < lowEdge x := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨fun n => Real.smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro t ht
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

/-- On the original undilated amplitude measure, every order of weighted
regularity gives the indicated power of decay for the cutoff error. -/
theorem priced_lowCutoff_error {L : ℝ} (hL : 1 ≤ L) {f : Amp} (k n : ℕ)
    (hf : X (k + n) f) :
    let d := pricedAmp c k (cutAmp c (lowCutoff x) (dilate L f) - dilate L f)
    Amplitude d ∧ normAmp d ≤
      ((1 + c.length) ^ k * (2 * c.length / (lowEdge x * L)) ^ n) * xNorm (k + n) f := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hE : 0 < lowEdge x := zero_lt_one.trans_le (le_max_left _ _)
  have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let a : ℝ := 2 * c.length / (lowEdge x * L)
  let w (p : Space3) := (1 + c.length * ‖p‖ / L) ^ k *
    (lowCutoff x (c.length * ‖p‖ / L) - 1)
  have hw : Measurable w := by
    have hχ := ((lowCutoff_spec x).1 0).continuous.measurable
    exact (((measurable_norm.const_mul c.length).div_const L).const_add 1).pow_const k |>.mul
      ((hχ.comp ((measurable_norm.const_mul c.length).div_const L)).sub_const 1)
  have ha : 0 ≤ a := by positivity
  have hb (p : Space3) : 1 ≤ bracket p := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb0 (p : Space3) : 0 ≤ bracket p := zero_le_one.trans (hb p)
  have hbp (p : Space3) : ‖p‖ ≤ bracket p := by
    exact (Real.le_sqrt (norm_nonneg p) (by positivity)).mpr (by linarith [sq_nonneg ‖p‖])
  have hbound (p : Space3) : |w p| ≤ ((1 + c.length) ^ k * a ^ n) * bracket p ^ (k+n) := by
    let z := c.length * ‖p‖ / L
    have hz : 0 ≤ z := by positivity
    have hsize : 1 + z ≤ (1 + c.length) * bracket p := by
      have hz' : z ≤ c.length * bracket p := by
        apply (div_le_iff₀ hLpos).mpr
        exact (mul_le_mul_of_nonneg_left (hbp p) hlen.le).trans
          (le_mul_of_one_le_right (mul_nonneg hlen.le (hb0 p)) hL)
      linarith [hb p]
    by_cases hp : z ≤ lowEdge x / 2
    · change |(1 + z) ^ k * (lowCutoff x z - 1)| ≤ _
      rw [(lowCutoff_spec x).2.2.1 z hp, sub_self, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg ha _))
        (pow_nonneg (hb0 p) _)
    · have hlarge : 1 ≤ a * bracket p := by
        have hmul := (lt_div_iff₀ hLpos).mp (lt_of_not_ge hp)
        change 1 ≤ (2 * c.length / (lowEdge x * L)) * bracket p
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity)).mpr
        have := mul_le_mul_of_nonneg_left (hbp p) (show 0 ≤ 2 * c.length by positivity)
        nlinarith
      have hdiff : |lowCutoff x z - 1| ≤ 1 := by
        have ht := (lowCutoff_spec x).2.1 z
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change |(1 + z) ^ k * (lowCutoff x z - 1)| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + z) ^ k)]
      calc
        _ ≤ ((1 + c.length) * bracket p) ^ k * (a * bracket p) ^ n :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hsize _)
            (hdiff.trans (one_le_pow₀ hlarge)) (abs_nonneg _)
            (pow_nonneg (mul_nonneg (by linarith) (hb0 p)) _)
        _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring
  have hv := QG.Scalar.Geometry.weighted_amplitude_of_X hf hw hbound
  have hd : pricedAmp c k (cutAmp c (lowCutoff x) (dilate L f) - dilate L f) =
      dilate L (weightedAmp f w) := by
    ext p i
    simp only [pricedAmp, cutAmp, weightedAmp, Pi.smul_apply, Pi.sub_apply, dilate,
      Complex.real_smul, w, norm_smul, Real.norm_eq_abs, abs_of_pos hLpos]
    have hz : c.length * (L * ‖p‖) / L = c.length * ‖p‖ := by field_simp
    rw [hz, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hd]
  exact ⟨dilate_valid hLpos hv.1, by simpa only [normAmp, dilate_pair hLpos] using hv.2⟩

end QG.Scalar.Laboratory
