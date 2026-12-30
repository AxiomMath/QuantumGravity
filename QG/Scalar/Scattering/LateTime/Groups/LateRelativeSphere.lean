import QG.Scalar.Scattering.LateTime.Groups.LateSphereShift
import QG.Scalar.Scattering.LateTime.Groups.LateVelocityBox

/-! Two translated lengths on a common relative variable. This covers a
pair of different input groups and the Gram kernel of a single opening. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- An exact square identity bounds the Taylor remainder of a length
even when the translated segment crosses zero. -/
theorem late_length_linear (p u : Space3) (hp : 0 < ‖p‖) :
    |‖p+u‖ - ‖p‖ - ⟪unitDirection p,u⟫_ℝ| ≤ ‖u‖^2 / ‖p‖ := by
  have h := norm_add_sq_real p u
  have h₁ := abs_norm_sub_norm_le (p+u) p
  rw [add_sub_cancel_left] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  have he : ‖p‖ * ⟪unitDirection p,u⟫_ℝ = ⟪p,u⟫_ℝ := by
    rw [unitDirection,real_inner_smul_left,mul_inv_cancel_left₀ hp.ne']
  rw [le_div_iff₀ hp]
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith only [h,h₂,he,sq_nonneg ‖u‖,sq_nonneg (‖p+u‖-‖p‖)]

private theorem late_relative_linear {t h η σ : ℝ} {p q : Space3}
    (ht : 0 < |t|) (hη : 0 < η) (hbig : 1 ≤ |t| * η^6)
    (hh : h = 1/(|t| * η^2)) (hσ : |σ| = 1)
    (hp : η ≤ ‖p‖) (hq : η ≤ ‖q‖)
    (hv : η ≤ ‖unitDirection p + σ • unitDirection q‖) :
    let w := (t*h) • (unitDirection p + σ • unitDirection q)
    1 ≤ ‖w‖*η ∧ ∀ a : Angle,
      |t * (‖p + h • a.val‖ + σ * ‖q + h • a.val‖) -
        t * (‖p‖ + σ * ‖q‖) - ⟪w,a.val⟫_ℝ| ≤ 2*η := by
  have hh' : 0 < h := hh.symm ▸ one_div_pos.mpr (by positivity)
  intro w
  constructor
  · dsimp only [w]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hh']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (mul_nonneg ht.le hh'.le)) hη.le)
    rw [hh]
    exact le_of_eq (by field_simp)
  intro a
  let u := h • a.val
  have hu : ‖u‖ = h := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg hh'.le,mem_sphere_zero_iff_norm.mp a.property,mul_one]
  let E (r : Space3) := ‖r+u‖ - ‖r‖ - ⟪unitDirection r,u⟫_ℝ
  have he {r : Space3} (hr : η ≤ ‖r‖) : |E r| ≤ h^2 / η := by
    refine (late_length_linear r u (hη.trans_le hr)).trans ?_
    rw [hu]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hη hr
  have hb : |t| * (h^2/η) ≤ η := by
    rw [hh]
    field_simp
    linarith
  rw [show t * (‖p + h • a.val‖ + σ * ‖q + h • a.val‖) -
      t * (‖p‖ + σ * ‖q‖) - ⟪w,a.val⟫_ℝ = t * (E p + σ * E q) by
    simp only [E,u,w,inner_add_left,real_inner_smul_left,real_inner_smul_right]
    ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ht.le).trans ?_
  rw [abs_mul,hσ,one_mul,mul_add,two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (he hp) ht.le).trans hb)
    ((mul_le_mul_of_nonneg_left (he hq) ht.le).trans hb)

/-- A small translation modulus suffices for the oscillatory gain.
The bad-set cost is integrated over the two independent momenta. -/
theorem late_relative_bound {f : Space3 → ℂ} {t η σ D : ℝ}
    (hf : Measurable f) (hη : η ∈ Ioc (0 : ℝ) 1) (hbig : 1 ≤ |t| * η^6)
    (hσ : |σ| = 1) (hD : 0 ≤ D) (hb : ∀ y, ‖f y‖ ≤ D)
    (hs : ∀ y, 1 < ‖y‖ → f y = 0)
    (hd : ∀ y u, ‖u‖ ≤ 1/(|t| * η^2) → ‖f (y+u) - f y‖ ≤ D*η)
    (p : Space3 × Space3) :
    ‖∫ y, cis (t * (‖p.1 + y‖ + σ * ‖p.2 + y‖)) * f y‖ ≤ 2*D *
      (3 * (volume : Measure Space3).real (Metric.closedBall 0 2) * η +
        volume.real (lateVelocityBad η σ p)) := by
  have hpos := hη.1
  have ht : 0 < |t| := pos_of_mul_pos_left (zero_lt_one.trans_le hbig) (by positivity)
  have hsmall : 1 ≤ |t| * η^2 :=
    hbig.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hpos.le hη.2 (by decide : 2 ≤ 6)) ht.le)
  have hh : 1/(|t| * η^2) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using hsmall)⟩
  refine late_sphere_shift (by fun_prop) hf hpos hh hD hb hs hd
    (measurableSet_lateVelocityBad η σ p) ?_ ?_
  · refine (lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top
      (x := (0 : Space3)) (r := 2))).ne
    exact fun _ hy => mem_closedBall_zero_iff.mpr hy.1
  intro y hy hy'
  have h : ¬ (‖p.1 + y‖ ≤ η ∨ ‖p.2 + y‖ ≤ η ∨
      ‖unitDirection (p.1 + y) + σ • unitDirection (p.2 + y)‖ ≤ η) :=
    fun h => hy' ⟨hy,h⟩
  simp only [not_or, not_le] at h
  obtain ⟨hp,hq,hv⟩ := h
  refine ⟨(t*(1/(|t| * η^2))) • (unitDirection (p.1+y) +
    σ • unitDirection (p.2+y)),?_⟩
  simpa only [add_assoc] using late_relative_linear ht hpos hbig rfl hσ hp.le hq.le hv.le

end QG.Scalar.Scattering
