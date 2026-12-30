import QG.Scalar.Scattering.LateTime.Angles.LateAngularWeight

/-! Local secants at fixed incoming shape. The shape price is
integrated just once, including the phase-variation term. -/

noncomputable section
open Filter Set Asymptotics
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : X} {B : ℝ}

theorem LateMotion.secant {f : X → Y} (h : LateMotion f x B) {T : ℝ} (hT : B < T) :
    ∀ᶠ y in 𝓝 x, ‖f x - f y‖ ≤ T*‖x-y‖ := by
  have hd := (h.1.differentiableAt one_ne_zero).hasFDerivAt
  filter_upwards [isLittleO_iff.mp hd.isLittleO (sub_pos.mpr hT)] with y hy
  rw [norm_sub_rev,norm_sub_rev x y]
  refine (norm_le_norm_sub_add _ (fderiv ℝ f x (y-x))).trans ?_
  refine (add_le_add hy ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)))).trans_eq ?_
  rw [← add_mul,sub_add_cancel]

variable {D L G T α t : ℝ} {p : X → Y} {A : X → ℂ} {φ : X → ℝ} {f : Y → ℂ}

/-- The phase estimate is used only on the support of the incoming
amplitude and the kernel. -/
theorem late_angular_modulus (hD : 0 ≤ D) (hL : 0 ≤ L) (hT : 1 ≤ T)
    (hG : 0 ≤ G) (hα : 0 ≤ α)
    (hf : ∀ y, ‖f y‖ ≤ D) (hl : ∀ y z, ‖f y-f z‖ ≤ L*‖y-z‖)
    (hp : LateMotion p x T) (ha : LateLabJet A x (T*G))
    (hφ : A x ≠ 0 → f (p x) ≠ 0 → ∀ᶠ y in 𝓝 x, |φ x-φ y| ≤ α*‖x-y‖) :
    let F := lateGroupWeight t A φ p f
    ‖F x‖ ≤ T*D*(G+1) ∧
      ∀ᶠ y in 𝓝 x, ‖F x-F y‖ ≤ 2*T^2*(D+L+|t| *α*D)*(G+1)*‖x-y‖ := by
  intro F
  let e (z : X) := cis (-t*φ z)
  have he (z) : ‖e z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have ht := zero_lt_one.trans_le hT
  have ha' : ‖A x‖ ≤ T*(G+1) :=
    ha.2.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le)
  have hsize : ‖A x * f (p x)‖ ≤ T*D*(G+1) := by
    rw [norm_mul,mul_right_comm T D]
    exact mul_le_mul ha' (hf _) (norm_nonneg _) (by positivity)
  have hphase : ∀ᶠ y in 𝓝 x, ‖(e x-e y)*(A x*f (p x))‖ ≤
      |t| *(α*‖x-y‖)*(T*D*(G+1)) := by
    by_cases h : A x * f (p x) = 0
    · filter_upwards with y
      rw [h,mul_zero,norm_zero]
      positivity
    filter_upwards [hφ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)] with y hy
    rw [norm_mul]
    apply mul_le_mul _ hsize (norm_nonneg _) (by positivity)
    refine (late_cis_difference _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have haM : LateMotion A x (T*G) := ⟨ha.1,ha.2.2⟩
  have hF (z : X) : F z = e z*(A z*f (p z)) := mul_left_comm _ _ _
  refine ⟨by rw [hF,norm_mul,he,one_mul]; exact hsize,?_⟩
  filter_upwards [hphase,hp.secant (show T < 2*T by linarith),
    haM.secant (show T*G < 2*T*(G+1) by nlinarith)] with y h₁ h₂ h₃
  have h₄ := (hl (p x) (p y)).trans (mul_le_mul_of_nonneg_left h₂ hL)
  have hTT : T ≤ T^2 := by rw [pow_two]; exact le_mul_of_one_le_right ht.le hT
  rw [hF,hF,show e x * (A x*f (p x)) - e y * (A y*f (p y)) =
    (e x-e y)*(A x*f (p x)) +
      e y*((A x-A y)*f (p y) + A x*(f (p x)-f (p y))) by ring]
  refine (norm_add_le _ _).trans ((add_le_add h₁ (show _ ≤ 2*T*(G+1)*‖x-y‖*D +
    T*(G+1)*(L*(2*T*‖x-y‖)) from ?_)).trans ?_)
  · rw [norm_mul,he,one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul h₃ (hf _) (norm_nonneg _) (by positivity))
      (mul_le_mul ha' h₄ (norm_nonneg _) (by positivity))
  calc
    _ = (T*(|t| *α*D) + 2*T*D + 2*T^2*L)*(G+1)*‖x-y‖ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_add,mul_add]
      linarith only [mul_le_mul_of_nonneg_right hTT hD,
        mul_le_mul_of_nonneg_right hTT (show 0 ≤ |t| *α*D by positivity),
        show 0 ≤ T^2*(|t| *α*D) by positivity]

end QG.Scalar.Scattering
