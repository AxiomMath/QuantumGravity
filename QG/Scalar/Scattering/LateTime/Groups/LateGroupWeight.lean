import QG.Scalar.Scattering.LateTime.Groups.LateGroupProfile
import QG.Scalar.Scattering.LateTime.Groups.LateSphereCancel

/-! Support-local estimates for a translated packet with a phase correction.
A small secant is needed only when both packets are nonzero. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {D L T α t : ℝ} {f : Y → ℂ} {p : X → Y} {A : X → ℂ} {φ : X → ℝ}

def lateGroupWeight (t : ℝ) (A : X → ℂ) (φ : X → ℝ) (p : X → Y) (f : Y → ℂ) (x : X) : ℂ :=
  A x * (cis (-t*φ x) * f (p x))

private theorem late_group_weight_phase {x y : X}
    (hf : ∀ z, ‖f z‖ ≤ D) (hl : ∀ z w, ‖f z - f w‖ ≤ L*‖z-w‖)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hT : 1 ≤ T) (hα : 0 ≤ α)
    (hp : ‖p x - p y‖ ≤ T*‖x-y‖) (ha : LateSecant T ‖x-y‖ (A x) (A y))
    (hφ : lateGroupWeight t A φ p f y ≠ 0 → |φ x-φ y| ≤ α * T * ‖x-y‖) :
    ‖lateGroupWeight t A φ p f x - lateGroupWeight t A φ p f y‖ ≤
      2*T^2*(D+L+|t| *α*D)*‖x-y‖ := by
  have ht := zero_le_one.trans hT
  let d := ‖x-y‖
  let e := fun x => cis (-t*φ x)
  have he (z) : ‖e z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hdiff : ‖A x * f (p x) - A y * f (p y)‖ ≤ T^2*(D+L)*d := by
    rw [show A x * f (p x) - A y * f (p y) =
      (A x-A y)*f (p x) + A y*(f (p x)-f (p y)) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h₁ : ‖A x-A y‖ ≤ T^2*d := ha.diff.trans (mul_le_mul_of_nonneg_right
      (by rw [pow_two]; exact le_mul_of_one_le_left ht hT) (norm_nonneg _))
    have h₂ := (hl (p x) (p y)).trans (mul_le_mul_of_nonneg_left hp hL)
    exact (add_le_add (mul_le_mul h₁ (hf _) (norm_nonneg _) (by unfold d; positivity))
      (mul_le_mul ha.right h₂ (norm_nonneg _) ht)).trans_eq (by unfold d; ring)
  have hphase : ‖(e x-e y)*(A y*f (p y))‖ ≤ T^2*(|t| *α*D)*d := by
    by_cases hz : lateGroupWeight t A φ p f y = 0
    · have hzero : A y * f (p y) = 0 := by
        rw [lateGroupWeight,mul_left_comm] at hz
        exact (mul_eq_zero.mp hz).resolve_left
          (norm_ne_zero_iff.mp ((he y).trans_ne one_ne_zero))
      rw [hzero,mul_zero,norm_zero]
      unfold d
      positivity
    have h₁ : ‖e x - e y‖ ≤ |t| *(α*T*d) := by
      refine (late_cis_difference _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_left (hφ hz) (abs_nonneg _)
    rw [norm_mul,norm_mul]
    exact (mul_le_mul h₁ (mul_le_mul ha.right (hf _) (norm_nonneg _) ht)
      (by positivity) (by unfold d; positivity)).trans_eq (by ring)
  change ‖A x * (e x * f (p x)) - A y * (e y * f (p y))‖ ≤ _
  rw [show A x * (e x * f (p x)) - A y * (e y * f (p y)) =
    e x * (A x*f (p x) - A y*f (p y)) + (e x-e y)*(A y*f (p y)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,he,one_mul]
  refine (add_le_add hdiff hphase).trans ?_
  rw [← add_mul,← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) one_le_two) (by positivity)) (norm_nonneg _)

/-- The same polynomial covers long secants by the two pointwise bounds. -/
theorem late_group_weight (hL : 0 ≤ L) (hD : 0 ≤ D) (hT : 1 ≤ T) (hα : 0 ≤ α)
    (hf : ∀ z, ‖f z‖ ≤ D) (hl : ∀ z w, ‖f z - f w‖ ≤ L*‖z-w‖)
    (h : ∀ x, lateGroupWeight t A φ p f x ≠ 0 → ∀ y, ‖x-y‖ ≤ T⁻¹ →
      ‖p x - p y‖ ≤ T*‖x-y‖ ∧ LateSecant T ‖x-y‖ (A x) (A y) ∧
      (lateGroupWeight t A φ p f y ≠ 0 → |φ x-φ y| ≤ α*T*‖x-y‖)) :
    let g := lateGroupWeight t A φ p f
    (∀ x, ‖g x‖ ≤ T*D) ∧ ∀ x y, ‖g x-g y‖ ≤ 2*T^2*(D+L+|t| *α*D)*‖x-y‖ := by
  intro g
  have ht := zero_lt_one.trans_le hT
  have hb (x) : ‖g x‖ ≤ T*D := by
    by_cases hx : g x = 0
    · rw [hx,norm_zero]; positivity
    have hA := (h x hx x (by rw [sub_self,norm_zero]; positivity)).2.1.left
    unfold g
    rw [lateGroupWeight,norm_mul,norm_mul,
      show ‖cis (-t*φ x)‖ = 1 from Complex.norm_exp_I_mul_ofReal _,one_mul]
    exact mul_le_mul hA (hf _) (norm_nonneg _) ht.le
  refine ⟨hb,?_⟩
  intro x y
  by_cases hd : ‖x-y‖ ≤ T⁻¹
  · by_cases hx : g x = 0
    · by_cases hy : g y = 0
      · rw [hx,hy,sub_zero,norm_zero]
        positivity
      rw [norm_sub_rev,norm_sub_rev x y]
      rw [norm_sub_rev] at hd
      obtain ⟨hp,ha,hφ⟩ := h y hy x hd
      exact late_group_weight_phase hf hl hL hD hT hα hp ha hφ
    obtain ⟨hp,ha,hφ⟩ := h x hx y hd
    exact late_group_weight_phase hf hl hL hD hT hα hp ha hφ
  have hd' := le_of_not_ge hd
  refine (norm_sub_le _ _).trans ((add_le_add (hb x) (hb y)).trans ?_)
  calc
    _ = 2*T^2*D*T⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right hL) (by positivity))
        (by positivity)) hd' (by positivity) (by positivity)

end QG.Scalar.Scattering
