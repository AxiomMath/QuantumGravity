import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureInterpolation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The two weighted radial interval placements used in the enclosure. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial (L^2) norm on a real interval with weight ( |x|,dx ). -/
def areaRadialNorm (f : ℝ → E) (a b : ℝ) : ℝ :=
  Real.sqrt (∫ x in Icc a b, |x| * ‖f x‖^2)

theorem areaRadialNorm_nonneg (f : ℝ → E) (a b : ℝ) :
    0 ≤ areaRadialNorm f a b := Real.sqrt_nonneg _

private theorem areaRadial_integrable (f : ℝ → E) (hf : Continuous f) (a b : ℝ) :
    IntegrableOn (fun x => |x| * ‖f x‖^2) (Icc a b) :=
  (continuous_abs.mul (hf.norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc

private theorem radial_sample (f : ℝ → E) (hf : Continuous f) {n : ℕ} {b l u : ℝ}
    (hWidth : u-l = 1/(2*((n : ℝ)+1))) (hSubset : Icc l u ⊆ Icc b (b+1))
    (hWeight : ∀ x ∈ Icc b (b+1), 1 ≤ |x|) :
    ∃ x ∈ Icc l u, ‖f x‖ ≤ Real.sqrt (2*((n : ℝ)+1))*areaRadialNorm f b (b+1) := by
  have hlu : l ≤ u := by
    have hWidthPos : 0 < (1 : ℝ)/(2*((n : ℝ)+1)) := by positivity
    linarith only [hWidth, hWidthPos]
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlu)
    (hf.norm.pow 2).continuousOn
  let J : ℝ := ∫ x in Icc b (b+1), |x| * ‖f x‖^2
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun x _ =>
    mul_nonneg (abs_nonneg x) (sq_nonneg _)
  have hAverage : (1/(2*((n : ℝ)+1)))*‖f y‖^2 ≤ J := by
    calc
      _ = ∫ _ in Icc l u, ‖f y‖^2 := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu),
          smul_eq_mul, hWidth]
      _ ≤ ∫ x in Icc l u, |x| * ‖f x‖^2 := by
        apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
          (areaRadial_integrable f hf l u) measurableSet_Icc
        intro x hx
        exact (hymin hx).trans (le_mul_of_one_le_left (sq_nonneg _) (hWeight x (hSubset hx)))
      _ ≤ J := setIntegral_mono_set (areaRadial_integrable f hf b (b+1))
        (ae_of_all _ fun x => mul_nonneg (abs_nonneg x) (sq_nonneg _))
        (ae_of_all _ fun x => show x ∈ Icc l u → x ∈ Icc b (b+1) from fun hx => hSubset hx)
  have hsq : ‖f y‖^2 ≤ (2*((n : ℝ)+1))*J := by
    rw [div_mul_eq_mul_div, one_mul] at hAverage
    simpa only [mul_comm] using (div_le_iff₀ (show (0 : ℝ) < 2*((n : ℝ)+1) by positivity)).mp hAverage
  refine ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) (by unfold areaRadialNorm; positivity)).mp ?_⟩
  change ‖f y‖^2 ≤ (Real.sqrt (2*((n : ℝ)+1))*Real.sqrt J)^2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hJ]
  exact hsq

variable [NormedSpace ℝ E]

/-- Compare a continuous profile to a polynomial using the exact weighted
radial norm of the profile in the unit band. -/
theorem areaRadialApprox_bound_unitBand (f : ℝ → E) (hf : Continuous f) (n : ℕ)
    (c : ℕ → E) {b x δ : ℝ} (hδ : 0 ≤ δ)
    (hWeight : ∀ y ∈ Icc b (b+1), 1 ≤ |y|)
    (hNear : ∀ y ∈ Icc b (b+1), |x-y| ≤ 3)
    (hApprox : ∀ y ∈ Icc b (b+1), ‖f y - areaRadialPolynomial n c y‖ ≤ δ)
    (hHere : ‖f x - areaRadialPolynomial n c x‖ ≤ δ) :
    ‖f x‖ ≤ (144 : ℝ)^(n+1) * (areaRadialNorm f b (b+1) + δ) + δ := by
  let m : ℝ := (n : ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  let l (i : ℕ) : ℝ := b+((i : ℝ)+1/4)/m
  let u (i : ℕ) : ℝ := b+((i : ℝ)+3/4)/m
  let B := Real.sqrt (2*m)*areaRadialNorm f b (b+1)
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (areaRadialNorm_nonneg ..)
  have hSubset (i : ℕ) (hi : i ≤ n) : Icc (l i) (u i) ⊆ Icc b (b+1) := by
    intro y hy
    have h₁ : b ≤ l i := le_add_of_nonneg_right (by positivity)
    have h₂ : u i ≤ b+1 := by
      apply add_le_add_right
      apply (div_le_one₀ hm).mpr
      have hi' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
      dsimp [m]
      linarith only [hi']
    exact ⟨h₁.trans hy.1, hy.2.trans h₂⟩
  have hWidth (i : ℕ) : u i-l i = 1/(2*m) := by
    dsimp only [l, u]
    field_simp
    ring
  have hNodes (i : ℕ) (hi : i ≤ n) : ∃ y ∈ Icc (l i) (u i), ‖f y‖ ≤ B :=
    radial_sample f hf (hWidth i) (hSubset i hi) hWeight
  classical
  let v (i : ℕ) : ℝ := if h : i ≤ n then (hNodes i h).choose else 0
  have hv (i : ℕ) (hi : i ≤ n) : v i ∈ Icc (l i) (u i) ∧ ‖f (v i)‖ ≤ B := by
    simpa only [v, dite_eq_left hi] using (hNodes i hi).choose_spec
  have hSep (i j : ℕ) (hij : i < j) (hj : j ≤ n) : ((j : ℝ)-i)/(2*m) ≤ v j-v i := by
    have hCast : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast hij
    calc
      _ ≤ l j-u i := by
        dsimp only [l, u]
        have h : ((j : ℝ)-i)/(2*m) ≤ ((j : ℝ)-i-1/2)/m := by
          rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hm]
          linarith only [hCast]
        convert h using 1
        field_simp
        ring
      _ ≤ _ := sub_le_sub (hv j hj).1.1 (hv i (hij.le.trans hj)).1.2
  have hValue (j : ℕ) (hj : j ≤ n) : ‖areaRadialPolynomial n c (v j)‖ ≤ B + δ := by
    have hAt := hApprox _ (hSubset j hj (hv j hj).1)
    calc
      _ = ‖f (v j) + (areaRadialPolynomial n c (v j) - f (v j))‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hv j hj).2 (by rwa [norm_sub_rev]))
  have hEval := areaRadialPolynomial_bound_of_nodes n c v x (B+δ) (add_nonneg hB hδ)
    (fun j hj => hNear _ (hSubset j hj (hv j hj).1)) hSep hValue
  have hN : m ≤ (2 : ℝ)^n := by
    unfold m
    exact_mod_cast n.lt_two_pow_self
  have hScale : Real.sqrt (2*m) ≤ (2 : ℝ)^(n+1) := by
    have h₁ : 1 ≤ 2*m := by dsimp [m]; linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h₂ : Real.sqrt (2*m) ≤ 2*m := by
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2*m by positivity)])
    rw [pow_succ' (2 : ℝ)]
    exact h₂.trans (mul_le_mul_of_nonneg_left hN (by positivity))
  have hFactor : 3*(72 : ℝ)^n*(2 : ℝ)^(n+1) ≤ (144 : ℝ)^(n+1) := by
    rw [pow_succ' (2 : ℝ), pow_succ' (144 : ℝ)]
    calc
      _ = 6*(144 : ℝ)^n := by rw [show (144 : ℝ) = 72*2 by norm_num, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hB' : B+δ ≤ (2 : ℝ)^(n+1)*(areaRadialNorm f b (b+1)+δ) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hScale (areaRadialNorm_nonneg ..))
      (le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hFinal : 3*(72 : ℝ)^n*(B+δ) ≤ (144 : ℝ)^(n+1)*(areaRadialNorm f b (b+1)+δ) := by
    calc
      _ ≤ 3*(72 : ℝ)^n*((2 : ℝ)^(n+1)*(areaRadialNorm f b (b+1)+δ)) :=
        mul_le_mul_of_nonneg_left hB' (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hFactor (add_nonneg (areaRadialNorm_nonneg ..) hδ)
  calc
    _ = ‖areaRadialPolynomial n c x + (f x - areaRadialPolynomial n c x)‖ := by
      congr 1
      abel
    _ ≤ 3*(72 : ℝ)^n*(B+δ)+δ := (norm_add_le _ _).trans (add_le_add hEval hHere)
    _ ≤ _ := add_le_add_left hFinal _

/-- Compare a polynomial evaluation with the exact weighted radial norm. -/
theorem areaRadialPolynomial_bound_unitBand (n : ℕ) (c : ℕ → E) {b x : ℝ}
    (hWeight : ∀ y ∈ Icc b (b+1), 1 ≤ |y|)
    (hNear : ∀ y ∈ Icc b (b+1), |x-y| ≤ 3) :
    ‖areaRadialPolynomial n c x‖ ≤ (144 : ℝ)^(n+1) *
      areaRadialNorm (areaRadialPolynomial n c) b (b+1) := by
  simpa only [add_zero] using areaRadialApprox_bound_unitBand (areaRadialPolynomial n c)
    (areaRadialPolynomial_continuous n c) n c (x := x) (δ := 0) le_rfl hWeight hNear
    (fun _ _ => by simp) (by simp)

/-- The positive band observes a polynomial on the full original radial interval. -/
theorem areaRadialPolynomial_positivePlacement (n : ℕ) (c : ℕ → E) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 2) :
    ‖areaRadialPolynomial n c x‖ ≤ (144 : ℝ)^(n+1)*areaRadialNorm (areaRadialPolynomial n c) 1 2 := by
  rw [← show (1 : ℝ) + 1 = 2 by norm_num]
  apply areaRadialPolynomial_bound_unitBand n c (b := 1)
  · intro y hy
    exact hy.1.trans (le_abs_self _)
  · intro y hy
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

/-- The reflected band observes a polynomial on the low positive radial interval. -/
theorem areaRadialPolynomial_negativePlacement (n : ℕ) (c : ℕ → E) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖areaRadialPolynomial n c x‖ ≤ (144 : ℝ)^(n+1)*areaRadialNorm (areaRadialPolynomial n c) (-2) (-1) := by
  rw [← show (-2 : ℝ) + 1 = -1 by norm_num]
  apply areaRadialPolynomial_bound_unitBand n c (b := -2)
  · intro y hy
    exact (show 1 ≤ -y by linarith only [hy.2]).trans (neg_le_abs _)
  · intro y hy
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

omit [NormedSpace ℝ E] in
/-- The weighted norm on either target interval is bounded by twice a
pointwise bound. The weight and integration domain are kept literal. -/
theorem areaRadialNorm_le_two {f : ℝ → E} (hf : Continuous f) {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc a b, ‖f x‖ ≤ B) : areaRadialNorm f a b ≤ 2*B := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hi : (∫ x in Icc a b, |x| * ‖f x‖^2) ≤ ∫ _ in Icc a b, 2*B^2 := by
    refine setIntegral_mono_on (areaRadial_integrable f hf a b)
      (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc fun x hx => ?_
    rw [abs_of_nonneg (ha.trans hx.1)]
    exact mul_le_mul (hx.2.trans hb) (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2)
      (sq_nonneg _) (by norm_num)
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul] at hi
  refine hi.trans ?_
  calc
    _ ≤ 2*(2*B^2) := mul_le_mul_of_nonneg_right (by linarith only [hb, ha]) (by positivity)
    _ = _ := by ring

end QG.Scalar.Laboratory
