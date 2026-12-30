import QG.ScalarModel.BlackHoles.Barriers
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform integrable domination for the scaled Volterra system. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Barriers

def scaledPhase (z : ℂ) (t : ℝ) : ℂ := ↑(Real.exp t) + 2 * z * t

def scaledWeight (a c : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let w := (↑(Real.exp t) : ℂ) + 2 * z
  ↑(Real.exp t) / (2 * Complex.I) * (a / w ^ 2 + c * z / w ^ 3)

def scaledKernel (a c : ℝ) (z : ℂ) (t : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let p := 2 * Complex.I * scaledPhase z t
  let b := scaledWeight a c z t
  (b * (q.1 + Complex.exp (-p) * q.2), -b * (Complex.exp p * q.1 + q.2))

private theorem scaledDenom_re (z : ℂ) (t : ℝ) :
    ((↑(Real.exp t) : ℂ) + 2 * z).re = Real.exp t + 2 * z.re := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero]

private theorem scaledDenom_ne {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    (↑(Real.exp t) : ℂ) + 2 * z ≠ 0 := by
  intro he
  have hre := scaledDenom_re z t
  rw [he, Complex.zero_re] at hre
  linarith [Real.exp_pos t]

theorem scaledKernel_continuous (a c : ℝ) {z : ℂ} (hz : 0 < z.re)
    {f : ℝ → ℂ × ℂ} (hf : Continuous f) :
    Continuous (fun t => scaledKernel a c z t (f t)) := by
  dsimp only [scaledKernel, scaledWeight, scaledPhase]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  fun_prop (disch :=
    first
    | exact hI
    | exact pow_ne_zero _ (scaledDenom_ne hz _)
    | intro t; exact hI
    | intro t; exact pow_ne_zero _ (scaledDenom_ne hz t))

theorem scaledKernel_diff (a c t : ℝ) {z : ℂ} (hz : 0 < z.re)
    {f : ℂ → ℂ × ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun w => scaledKernel a c w t (f w)) z := by
  dsimp only [scaledKernel, scaledWeight, scaledPhase]
  fun_prop (disch := first | exact pow_ne_zero _ (scaledDenom_ne hz _) | simp)

private theorem integrable_scaled_decay : Integrable (fun t : ℝ => Real.exp (-|t| / 2)) := by
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun
      (fun t ht => ?_) measurableSet_Iic
    change Real.exp (1 / 2 * t) = Real.exp (-|t| / 2)
    rw [abs_of_nonpos ht]
    congr 1
    ring
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 0).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    change Real.exp (-1 / 2 * t) = Real.exp (-|t| / 2)
    rw [abs_of_nonneg (Set.mem_Ioi.mp ht).le]
    congr 1
    ring
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem scaledDecay_bound {x d : ℝ} (hx : 0 < x) (t : ℝ)
    (htexp : Real.exp t ≤ d) (hxd : x ≤ d) :
    Real.exp t / d ^ 2 ≤ (1 + 1 / x ^ 2) * Real.exp (-|t|) := by
  have he := (Real.exp_pos t).le
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    calc
      _ ≤ Real.exp t / (Real.exp t) ^ 2 :=
        div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ he htexp 2)
      _ = Real.exp (-t) := by
        rw [Real.exp_neg]
        field_simp
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_neg (lt_of_not_ge ht), neg_neg]
    calc
      _ ≤ Real.exp t / x ^ 2 :=
        div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ hx.le hxd 2)
      _ = (1 / x ^ 2) * Real.exp t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he

private theorem scaledPhase_exp_bound {z : ℂ} (hz : |z.im| ≤ 1 / 8) (t : ℝ) :
    let p := 2 * Complex.I * scaledPhase z t
    ‖Complex.exp p‖ ≤ Real.exp (|t| / 2) ∧ ‖Complex.exp (-p)‖ ≤ Real.exp (|t| / 2) := by
  let p := 2 * Complex.I * scaledPhase z t
  change ‖Complex.exp p‖ ≤ _ ∧ ‖Complex.exp (-p)‖ ≤ _
  have hp : p.re = -4 * z.im * t := by
    norm_num [p, scaledPhase, Complex.mul_re, Complex.mul_im, Complex.add_im]
    ring
  have hpAbs : |p.re| ≤ |t| / 2 := calc
    _ = 4 * |z.im| * |t| := by simp [hp, abs_mul]
    _ ≤ (4 * (1 / 8)) * |t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (abs_nonneg _)
    _ = _ := by ring
  simp only [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re]
  exact ⟨(le_abs_self _).trans hpAbs, (neg_le_abs _).trans hpAbs⟩

private theorem scaledWeight_bound (a c : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : x / 2 < z.re) (hzNorm : ‖z‖ ≤ x + 1) (t : ℝ) :
    ‖scaledWeight a c z t‖ ≤
      ((1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))) * Real.exp (-|t|) := by
  let w : ℂ := ↑(Real.exp t) + 2 * z
  let d : ℝ := ‖w‖
  have hreal : Real.exp t + 2 * z.re ≤ d := (scaledDenom_re z t) ▸ Complex.re_le_norm w
  have hdt : Real.exp t ≤ d := by linarith
  have hdx : x ≤ d := by linarith [Real.exp_pos t]
  have hd : 0 < d := hx.trans_le hdx
  have hw : w ≠ 0 := scaledDenom_ne (by linarith) t
  have hsplit : scaledWeight a c z t =
      ((↑(Real.exp t) : ℂ) / (2 * Complex.I * w ^ 2)) * ((a : ℂ) + c * (z / w)) := by
    change ((↑(Real.exp t) : ℂ) / (2 * Complex.I)) * (a / w ^ 2 + c * z / w ^ 3) = _
    field_simp [hw, Complex.I_ne_zero]
  have hlead : ‖(↑(Real.exp t) : ℂ) / (2 * Complex.I * w ^ 2)‖ ≤ Real.exp t / d ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity)
      (by change d ^ 2 ≤ 2 * d ^ 2; nlinarith [sq_nonneg d])
  have hzw : ‖z / w‖ ≤ (x + 1) / x := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hx hdx).trans
      (div_le_div_of_nonneg_right hzNorm hx.le)
  have hcoef : ‖(a : ℂ) + c * (z / w)‖ ≤ ‖a‖ + ‖c‖ * ((x + 1) / x) := calc
    _ ≤ ‖(a : ℂ)‖ + ‖(c : ℂ) * (z / w)‖ := norm_add_le _ _
    _ ≤ _ := by
      simpa only [Complex.norm_real, norm_mul] using
        add_le_add_right (mul_le_mul_of_nonneg_left hzw (norm_nonneg c)) ‖a‖
  rw [hsplit, norm_mul]
  calc
    _ ≤ ((1 + 1 / x ^ 2) * Real.exp (-|t|)) * (‖a‖ + ‖c‖ * ((x + 1) / x)) :=
      mul_le_mul (hlead.trans (scaledDecay_bound hx t hdt hdx)) hcoef (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem scaledKernel_bound (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ U : Set ℂ, IsOpen U ∧ ↑x ∈ U ∧ (∀ z ∈ U, 0 < z.re) ∧
      ∃ m : ℝ → ℝ, Continuous m ∧ Integrable m ∧ (∀ t, 0 ≤ m t) ∧
        ∀ z ∈ U, ∀ t q, ‖scaledKernel a c z t q‖ ≤ m t * ‖q‖ := by
  let U : Set ℂ := {z | x / 2 < z.re ∧ |z.im| < 1 / 8 ∧ ‖z‖ < x + 1}
  let C := (1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        (isOpen_lt continuous_norm continuous_const))
  have hxU : (x : ℂ) ∈ U := by
    change x / 2 < (x : ℂ).re ∧ |(x : ℂ).im| < 1 / 8 ∧ ‖(x : ℂ)‖ < x + 1
    simp [Complex.norm_real, Real.norm_of_nonneg hx.le, show x / 2 < x by linarith]
  refine ⟨U, hopen, hxU, fun z hz => ?_, fun t => (2 * C) * Real.exp (-|t| / 2),
    by fun_prop, integrable_scaled_decay.const_mul _, fun t => by positivity, ?_⟩
  · have : x / 2 < z.re := hz.1
    linarith
  intro z hz t q
  let p := 2 * Complex.I * scaledPhase z t
  let b := scaledWeight a c z t
  let r := Real.exp (|t| / 2)
  have hr : 1 ≤ r := Real.one_le_exp (by positivity)
  have hb : ‖b‖ ≤ C * Real.exp (-|t|) := scaledWeight_bound a c hx hz.1 hz.2.2.le t
  obtain ⟨hp, hn⟩ := scaledPhase_exp_bound hz.2.1.le t
  have hmix {s u v : ℂ} (hs : ‖Complex.exp s‖ ≤ r) (hu : ‖u‖ ≤ ‖q‖) (hv : ‖v‖ ≤ ‖q‖) :
      ‖u + Complex.exp s * v‖ ≤ 2 * r * ‖q‖ := calc
    _ ≤ ‖u‖ + ‖Complex.exp s * v‖ := norm_add_le _ _
    _ ≤ r * ‖q‖ + r * ‖q‖ := by
      rw [norm_mul]
      exact add_le_add (hu.trans (le_mul_of_one_le_left (norm_nonneg q) hr))
        (mul_le_mul hs hv (norm_nonneg _) (by positivity))
    _ = _ := by ring
  have hexp : Real.exp (-|t|) * r = Real.exp (-|t| / 2) := by
    dsimp only [r]
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod {u : ℂ} (hu : ‖u‖ ≤ 2 * r * ‖q‖) :
      ‖b‖ * ‖u‖ ≤ (2 * C * Real.exp (-|t| / 2)) * ‖q‖ := calc
    _ ≤ (C * Real.exp (-|t|)) * (2 * r * ‖q‖) :=
      mul_le_mul hb hu (norm_nonneg _) (by positivity)
    _ = 2 * C * (Real.exp (-|t|) * r) * ‖q‖ := by ring
    _ = _ := by rw [hexp]
  change ‖(b * (q.1 + Complex.exp (-p) * q.2), -b * (Complex.exp p * q.1 + q.2))‖ ≤ _
  apply norm_prod_le_iff.mpr
  constructor
  · simpa only [norm_mul] using hprod (hmix hn (norm_fst_le q) (norm_snd_le q))
  · simpa only [norm_mul, norm_neg, add_comm (Complex.exp p * q.1)] using
      hprod (hmix hp (norm_snd_le q) (norm_fst_le q))

end QG.Scalar.Barriers
