import QG.Scalar.Measurements.Area.Synthesis.MeshAssembly

/-! Explicit target moments for the exceptional event budget. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.Boson QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert}

theorem whiteLinear_scaled_pow_bound (S : Sectors K) (b : WhiteBasis)
    (v : realFrameSpace) {r : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ r) (n : ℕ) :
    (∫ y, |whiteLinear b v y / r|^n ∂Gaussian.law) ≤
      (n.factorial : ℝ) * (2 * Real.exp (1 / 2)) := by
  let t := r⁻¹
  let g := fun y => (n.factorial : ℝ) *
    (Real.exp (t * whiteLinear b v y) + Real.exp (-t * whiteLinear b v y))
  have hg : Integrable g Gaussian.law :=
    ((whiteLinear_exp_integrable S b v t).add (whiteLinear_exp_integrable S b v (-t))).const_mul _
  have hP : ∀ y, |whiteLinear b v y / r|^n ≤ g y := by
    intro y
    let z := t * whiteLinear b v y
    have hs : whiteLinear b v y / r = z := by dsimp [z, t]; ring
    have hc : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have he : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
      by_cases h : 0 ≤ z
      · rw [abs_of_nonneg h]
        linarith only [Real.exp_pos (-z)]
      · rw [abs_of_neg (not_le.mp h)]
        linarith only [Real.exp_pos z]
    rw [hs]
    have hh := (div_le_iff₀ hc).mp (Real.pow_div_factorial_le_exp |z| (abs_nonneg z) n)
    exact hh.trans (by
      change Real.exp |z| * (n.factorial : ℝ) ≤ (n.factorial : ℝ) *
        (Real.exp z + Real.exp (-t * whiteLinear b v y))
      rw [neg_mul, ← show z = t * whiteLinear b v y by rfl]
      exact (mul_le_mul_of_nonneg_right he hc.le).trans_eq (mul_comm _ _))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hg (ae_of_all _ hP)).trans ?_
  rw [show (∫ y, g y ∂Gaussian.law) =
    (n.factorial : ℝ) * (Real.exp (‖v‖^2 * t^2 / 2) + Real.exp (‖v‖^2 * (-t)^2 / 2)) by
    simp only [g, integral_const_mul]
    rw [integral_add (whiteLinear_exp_integrable S b v t) (whiteLinear_exp_integrable S b v (-t)),
      whiteLinear_exp_integral S b v t, whiteLinear_exp_integral S b v (-t)]]
  rw [neg_sq]
  have hV : ‖v‖^2 * t^2 ≤ 1 := by
    calc
      _ ≤ r^2 * t^2 := by gcongr
      _ = _ := by dsimp [t]; field_simp
  have he : Real.exp (‖v‖^2 * t^2 / 2) ≤ Real.exp (1 / 2) := by
    apply Real.exp_le_exp.mpr
    linarith only [hV]
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add he he) (by positivity)

theorem whiteMonomialCoordinate_pow_bound (S : Sectors K) (b : WhiteBasis)
    {f : Amp} (hf : Amplitude f) {r : ℝ} (hr : 0 < r)
    (hR : ‖whiteReal f hf‖ ≤ r) (hI : ‖whiteImag f hf‖ ≤ r) (k : ℕ) :
    lpNorm (fun y => whiteMonomialCoordinate b f hf r y ^ k) 4 Gaussian.law ^ 4 ≤
      (2 : ℝ)^(4*k) * (((4*k).factorial : ℝ) * (4 * Real.exp (1 / 2))) := by
  let n := 4*k
  let a := fun y => whiteLinear b (whiteReal f hf) y / r
  let d := fun y => whiteLinear b (whiteImag f hf) y / r
  rw [lpNorm_four_pow (whiteMonomialCoordinate_memLp_four S b hf r k).aestronglyMeasurable]
  simp only [norm_pow, ← pow_mul, mul_comm k]
  have hPoint (y : ℕ → ℝ) : ‖whiteMonomialCoordinate b f hf r y‖^n ≤
      (2 : ℝ)^n * (|a y|^n + |d y|^n) := by
    have hf' : ‖whiteMonomialCoordinate b f hf r y‖ ≤ |a y| + |d y| := by
      rw [whiteMonomialCoordinate, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
      dsimp [a, d]
      rw [abs_div, abs_div, abs_of_pos hr, ← add_div, div_mul_cancel₀ _ hr.ne']
      refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) hf' _).trans ?_
    rcases le_total |a y| |d y| with h | h
    · calc
        _ ≤ (2 * |d y|)^n := pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc
        _ ≤ (2 * |a y|)^n := pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ha : Integrable (fun y => |a y|^n) Gaussian.law := by
    have hl := (whiteLinear_memLp S b (whiteReal f hf) (n : ℝ≥0∞) (by simp)).mul_const r⁻¹
    simpa only [a, div_eq_mul_inv, Real.norm_eq_abs] using hl.integrable_norm_pow'
  have hd : Integrable (fun y => |d y|^n) Gaussian.law := by
    have hl := (whiteLinear_memLp S b (whiteImag f hf) (n : ℝ≥0∞) (by simp)).mul_const r⁻¹
    simpa only [d, div_eq_mul_inv, Real.norm_eq_abs] using hl.integrable_norm_pow'
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    ((ha.add hd).const_mul ((2 : ℝ)^n)) (ae_of_all _ hPoint)).trans ?_
  rw [integral_const_mul]
  change (2 : ℝ)^n * (∫ y, |a y|^n + |d y|^n ∂Gaussian.law) ≤ _
  rw [integral_add ha hd]
  have ha' := whiteLinear_scaled_pow_bound S b (whiteReal f hf) hr hR n
  have hd' := whiteLinear_scaled_pow_bound S b (whiteImag f hf) hr hI n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ y, |a y|^n ∂Gaussian.law) + (∫ y, |d y|^n ∂Gaussian.law) ≤
    (n.factorial : ℝ) * (4 * Real.exp (1 / 2))
  dsimp only [a, d]
  linarith only [ha', hd']

end QG.Scalar.Measurements.Area.Synthesis
