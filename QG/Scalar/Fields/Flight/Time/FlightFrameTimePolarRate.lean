import QG.Scalar.Fields.Flight.Time.FlightFrameTimePaired

/-! Divide the recovered real gradient readings by the incident
energy bound and the single width loss. The same normalization on
both parts gives the complex reading. -/

noncomputable section

namespace QG.Scalar.Fields

open Set MeasureTheory
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {R l X : Ξ → ℝ} {T : ℝ} {m : ℕ}
    {φ : Ξ → ℝ → ℂ}

private theorem timePolar_price {l X D : ℝ} (hl : 1 ≤ l) (hX : 1 ≤ X)
    (r : ℝ) {φ : ℂ} (hφ : ‖φ‖ = 1) (u v a b : ℝ)
    (hu : |u + r*l*a| ≤ D * X) (hv : |v + r*l*b| ≤ D * X) :
    ‖((X:ℂ)*l)⁻¹ * φ * (u + Complex.I*v) -
      ((-(r:ℂ)) / X) * (φ * (a + Complex.I*b))‖ ≤ 2*D := by
  have hl₀ := zero_lt_one.trans_le hl
  have hX₀ := zero_lt_one.trans_le hX
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) hX₀
  have he : ((X:ℂ)*l)⁻¹ * φ * (u + Complex.I*v) -
      ((-(r:ℂ)) / X) * (φ * (a + Complex.I*b)) =
      ((X:ℂ)*l)⁻¹ * φ * (((u+r*l*a : ℝ) : ℂ) + Complex.I * ((v+r*l*b : ℝ) : ℂ)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hl₀.ne',Complex.ofReal_ne_zero.mpr hX₀.ne']
    ring
  rw [he,norm_mul,norm_mul,hφ,mul_one,norm_inv,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hX₀.le,Real.norm_of_nonneg hl₀.le,inv_mul_le_iff₀ (mul_pos hX₀ hl₀)]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (add_le_add hu hv).trans ((show D * X + D * X = X*(2*D) by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hX₀.le hl) (by positivity)))

theorem flight_frame_time_polar_rate (hK : IsCompact K) (hq : ∀ x, q x ∈ K)
    (hR : ∀ x, 1 ≤ R x) (hT : 0 < T) (hX : ∀ x, 1 ≤ X x) (hl : ∀ x, 1 ≤ l x)
    (hScale : ∀ x, ((l x)⁻¹)^m ≤ 2*(R x)⁻¹)
    (hc : ∀ x, ContinuousOn (φ x) (Icc 0 T)) (hφ : ∀ x t, ‖φ x t‖ = 1)
    (r : ℝ) (u v a b : Ξ → ℝ → ℝ)
    (hu : ∀ x, ContinuousOn (u x) (Icc 0 T)) (hv : ∀ x, ContinuousOn (v x) (Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ x, ∀ t ∈ Icc 0 T, |u x t + r*l x*a x t| ≤ C * X x * ((l x)⁻¹)^m)
    (hb : ∀ x, ∀ t ∈ Icc 0 T, |v x t + r*l x*b x t| ≤ C * X x * ((l x)⁻¹)^m)
    (h : ∃ w : Ξ → ℝ → ℂ, FlightFrameTimeRate K q R T 1 w ∧
      ∃ D ≥ (0:ℝ), ∀ x, ∀ t ∈ Icc 0 T,
        ‖φ x t * ((a x t:ℂ) + Complex.I * (b x t:ℂ)) - w x t‖ ≤ D * ((l x)⁻¹)^m) :
    FlightFrameTimeRate K q R T 1 (fun x t =>
      ((X x:ℂ)*l x)⁻¹ * φ x t * ((u x t:ℂ) + Complex.I * (v x t:ℂ))) := by
  obtain ⟨w,hw,D,hD,error⟩ := h
  let z := fun x => (-(r:ℂ)) / X x
  have hz (x) : ‖z x‖ ≤ ‖r‖ := by
    have hX₀ := zero_le_one.trans (hX x)
    rw [show z x = (-(r:ℂ)) / X x from rfl,norm_div,norm_neg,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg hX₀]
    exact div_le_self (norm_nonneg r) (hX x)
  refine (hw.bounded_mul hR (norm_nonneg r) hz).close hK hq hT ?_
    (show 0 ≤ (2*C + ‖r‖*D)*2 by positivity) ?_
  · intro x
    exact (continuousOn_const.mul (hc x)).mul ((Complex.continuous_ofReal.comp_continuousOn (hu x)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hv x))))
  intro x t ht
  have hl₀ := zero_le_one.trans (hl x)
  have h₁ := timePolar_price (D := C*((l x)⁻¹)^m) (hl x) (hX x) r (hφ x t)
    (u x t) (v x t) (a x t) (b x t) (by rw [mul_right_comm C]; exact ha x t ht)
    (by rw [mul_right_comm C]; exact hb x t ht)
  let A := φ x t * ((a x t:ℂ) + Complex.I * (b x t:ℂ))
  have h₂ : ‖z x * A - z x * w x t‖ ≤ ‖r‖ * (D*((l x)⁻¹)^m) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (hz x) (error x t ht) (norm_nonneg _) (norm_nonneg _)
  rw [pow_one,mul_assoc _ 2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z x * A) _).trans ((add_le_add h₁ h₂).trans ?_)
  exact (show 2 * (C*((l x)⁻¹)^m) + ‖r‖ * (D*((l x)⁻¹)^m) =
    (2*C+‖r‖*D)*((l x)⁻¹)^m by ring).trans_le
      (mul_le_mul_of_nonneg_left (hScale x) (by positivity))

theorem flight_frame_time_complex_rate (hq : ∀ x, q x ∈ K) (hR : ∀ x, 1 ≤ R x)
    (hT : 0 < T) (A u v : Ξ → ℝ → ℂ)
    (h : ∀ z : ℂ, FlightFrameTimeRate K q R T 1 (fun x t =>
      A x t * (((star z * u x t).re : ℂ) + Complex.I * ((star z * v x t).re : ℂ)))) :
    FlightFrameTimeRate K q R T 1 (fun x t => A x t * (u x t + Complex.I * v x t)) := by
  have hi := (h Complex.I).bounded_mul hR (a := fun _ => Complex.I) (norm_nonneg _)
    (fun _ => le_rfl)
  have eq (a u v : ℂ) :
      a * (((star (1:ℂ) * u).re : ℂ) + Complex.I * ((star (1:ℂ) * v).re : ℂ)) +
        Complex.I * (a * (((star Complex.I * u).re : ℂ) +
          Complex.I * ((star Complex.I * v).re : ℂ))) = a * (u + Complex.I*v) := by
    simp only [star_one,one_mul,Complex.star_def,Complex.conj_I,neg_mul,Complex.neg_re,
      Complex.I_mul_re,neg_neg]
    rw [show a * (u.re + Complex.I*v.re) + Complex.I * (a * (u.im + Complex.I*v.im)) =
        a*((u.re + u.im*Complex.I) + Complex.I*(v.re + v.im*Complex.I)) by ring,
      Complex.re_add_im,Complex.re_add_im]
  simpa only [eq] using (h 1).add hi hq hT

end QG.Scalar.Fields
