import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.OrderClosed

/-! Projective coordinates of the signed chiral interval. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

/-- Inverse to `(r-a)/(b-r)`, on the finite chart `u ≠ -1`. -/
def areaProjectiveRadius (a b u : ℝ) : ℝ := (a + b * u) / (1 + u)

/-- Signed logit coordinates use positive values for the measured
interval and negative values for its projective complement. -/
def areaLogitRadius (a b : ℝ) (side t : ℝ) : ℝ :=
  areaProjectiveRadius a b (side * Real.exp t)

def areaLogitJacobian (a b : ℝ) (side t : ℝ) : ℝ :=
  (b-a) * (side * Real.exp t) / (1 + side * Real.exp t)^2

theorem areaProjectiveRadius_sub (a b : ℝ) {u v : ℝ}
    (hu : 1+u ≠ 0) (hv : 1+v ≠ 0) :
    areaProjectiveRadius a b u - areaProjectiveRadius a b v =
      (b-a) * (u-v) / ((1+u)*(1+v)) := by
  unfold areaProjectiveRadius
  field_simp
  ring

theorem areaProjectiveRadius_coordinate {a b u : ℝ} (hab : a < b) (hu : 1+u ≠ 0) :
    (areaProjectiveRadius a b u - a) / (b - areaProjectiveRadius a b u) = u := by
  have h₁ : areaProjectiveRadius a b u - a = (b-a)*u/(1+u) := by
    unfold areaProjectiveRadius
    field_simp
    ring
  have h₂ : b - areaProjectiveRadius a b u = (b-a)/(1+u) := by
    unfold areaProjectiveRadius
    field_simp
    ring
  rw [h₁, h₂]
  field_simp [sub_ne_zero.mpr hab.ne.symm]

theorem areaLogitRadius_mem_interval {a b : ℝ} (hab : a < b) (x : ℝ) :
    areaLogitRadius a b 1 x ∈ Ioo a b := by
  have h := Real.exp_pos x
  have hd : 0 < 1 + Real.exp x := by positivity
  unfold areaLogitRadius areaProjectiveRadius
  simp only [one_mul]
  exact ⟨(lt_div_iff₀ hd).2 (by nlinarith [mul_pos (sub_pos.mpr hab) h]),
    (div_lt_iff₀ hd).2 (by linarith)⟩

theorem areaLogitRadius_mem_exterior {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ≠ 0) :
    areaLogitRadius a b (-1) x ∈ Iio a ∪ Ioi b := by
  have he := Real.exp_pos x
  unfold areaLogitRadius areaProjectiveRadius
  simp only [neg_one_mul, ← sub_eq_add_neg, mem_union, mem_Iio, mem_Ioi, mul_neg]
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hd : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hn)
    left
    exact (div_lt_iff₀ hd).2 (by nlinarith [mul_pos (sub_pos.mpr hab) he])
  · have hd : 1 - Real.exp x < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hp)
    right
    exact (lt_div_iff_of_neg hd).2 (by linarith)

theorem areaLogitRadius_deriv (a b side x : ℝ) (h : 1+side*Real.exp x ≠ 0) :
    HasDerivAt (areaLogitRadius a b side) (areaLogitJacobian a b side x) x := by
  have hq := (Real.hasDerivAt_exp x).const_mul side
  have hn := ((hasDerivAt_const x a).add (hq.const_mul b))
  have hd := ((hasDerivAt_const x (1 : ℝ)).add hq)
  convert hn.div hd h using 1
  · rfl
  · simp only [areaLogitJacobian, Pi.add_apply, zero_add]
    field_simp [h]
    ring

/-- The negative chart covers the two affine parts of the full exterior.
The omitted parameter is the single projective point at infinity. -/
theorem areaLogitRadius_exterior_image {a b : ℝ} (hab : a < b) :
    areaLogitRadius a b (-1) '' ({0} : Set ℝ)ᶜ = Iio a ∪ Ioi b := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact areaLogitRadius_mem_exterior hab (by simpa using ht)
  · intro hr
    have hrb : r ≠ b := by
      rcases hr with h | h
      · exact ((show r < a from h).trans hab).ne
      · exact (show b < r from h).ne'
    let u := (r-a)/(b-r)
    have hu : u < 0 := by
      rcases hr with h | h
      · exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr ((show r < a from h).trans hab))
      · exact div_neg_of_pos_of_neg (sub_pos.mpr (hab.trans h)) (sub_neg.mpr h)
    have h₁ : 1 + u = (b-a)/(b-r) := by
      dsimp [u]
      field_simp [sub_ne_zero.mpr hrb.symm]
      ring
    have hne : 1 + u ≠ 0 :=
      h₁.trans_ne (div_ne_zero (sub_ne_zero.mpr hab.ne.symm) (sub_ne_zero.mpr hrb.symm))
    let t := Real.log (-u)
    have he : -Real.exp t = u := by rw [Real.exp_log (neg_pos.mpr hu), neg_neg]
    have ht : t ≠ 0 := by
      intro ht
      have hv : u = -1 := by simpa only [ht, Real.exp_zero] using he.symm
      exact hne (by rw [hv]; norm_num)
    refine ⟨t, by simpa using ht, ?_⟩
    simp only [areaLogitRadius, neg_one_mul, he]
    unfold areaProjectiveRadius
    rw [h₁]
    dsimp [u]
    field_simp [sub_ne_zero.mpr hrb.symm, sub_ne_zero.mpr hab.ne.symm]
    ring

theorem areaLogitRadius_exterior_injOn {a b : ℝ} (hab : a < b) :
    InjOn (areaLogitRadius a b (-1)) (({0} : Set ℝ)ᶜ) := by
  have hx (t : ℝ) (ht : t ≠ 0) : 1 + -(Real.exp t) ≠ 0 := by
    intro he
    apply ht (Real.exp_injective _)
    rw [Real.exp_zero]
    linarith
  intro u hu v hv h
  have hU := areaProjectiveRadius_coordinate hab (hx u (by simpa using hu))
  have hV := areaProjectiveRadius_coordinate hab (hx v (by simpa using hv))
  simp only [areaLogitRadius, neg_one_mul] at h
  rw [h] at hU
  exact Real.exp_injective (neg_injective (hU.symm.trans hV))

/-- The inverse absolute exterior Jacobian, in the coordinate in which
the orbit is translated. -/
theorem areaLogit_exterior_invJacobian {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ≠ 0) :
    |areaLogitJacobian a b (-1) t|⁻¹ =
      (Real.exp t + Real.exp (-t) - 2)/(b-a) := by
  have he : 1 - Real.exp t ≠ 0 := by
    intro h
    apply ht (Real.exp_injective _)
    rw [Real.exp_zero]
    linarith
  have hden := sq_pos_of_ne_zero he
  have hj : areaLogitJacobian a b (-1) t < 0 := by
    unfold areaLogitJacobian
    simp only [neg_one_mul, ← sub_eq_add_neg]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab)
      (neg_lt_zero.mpr (Real.exp_pos t))) hden
  rw [abs_of_neg hj, areaLogitJacobian, neg_one_mul, ← sub_eq_add_neg, Real.exp_neg]
  field_simp [he, (Real.exp_pos t).ne', (sub_pos.mpr hab).ne']
  ring

theorem areaLogit_exterior_invJacobian_le {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ≠ 0) :
    |areaLogitJacobian a b (-1) t|⁻¹ ≤ 2 * Real.exp |t| / (b-a) := by
  rw [areaLogit_exterior_invJacobian hab ht]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  linarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]

private theorem areaLogit_exp_cosh (x y : ℝ) :
    (2 * Real.cosh ((x-y)/2))^2 * (Real.exp x * Real.exp y) =
      (Real.exp x + Real.exp y)^2 := by
  have hsum : 2 * Real.cosh ((x-y)/2) * Real.exp ((x+y)/2) =
      Real.exp x + Real.exp y := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      add_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring
  have hsquare : (Real.exp ((x+y)/2))^2 = Real.exp x * Real.exp y := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← hsquare, ← mul_pow, hsum]

/-- The exact mixed chiral kernel. The exterior Jacobian is reversed
and the pole at `y=0` is absent from the resulting log-coordinate kernel. -/
theorem areaLogit_cross_kernel {a b : ℝ} (hab : a < b) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    areaLogitJacobian a b 1 x * -areaLogitJacobian a b (-1) y /
      (areaLogitRadius a b 1 x - areaLogitRadius a b (-1) y)^2 =
      1 / (4 * Real.cosh ((x-y)/2)^2) := by
  simp only [areaLogitJacobian, areaLogitRadius, one_mul, neg_one_mul]
  have hu : 1 + Real.exp x ≠ 0 := by positivity
  have hv : 1 + -Real.exp y ≠ 0 := by
    have hey : Real.exp y ≠ 1 := fun hy' => hy (Real.exp_injective (hy'.trans Real.exp_zero.symm))
    exact fun h => hey (by linarith)
  have hsum : Real.exp x + Real.exp y ≠ 0 := by positivity
  have hba : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [areaProjectiveRadius_sub a b hu hv, sub_neg_eq_add]
  calc
    _ = (Real.exp x * Real.exp y) / (Real.exp x + Real.exp y)^2 := by
      field_simp [hba, hu, hv, hsum]
    _ = _ := by
      rw [← areaLogit_exp_cosh x y]
      field_simp [(Real.exp_pos x).ne', (Real.exp_pos y).ne', (Real.cosh_pos ((x-y)/2)).ne']
      ring

end QG.Scalar.Laboratory
