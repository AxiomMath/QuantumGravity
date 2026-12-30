import QG.Scalar.Scattering.Shifts.LateSpinVector

/-! Jitter estimates for the two spin slots, before summation against
the sampled packet. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem late_scalar_product {D Δ x y u v : ℝ} (hD : 0 ≤ D) (hΔ : 0 ≤ Δ)
    (hx : |x| ≤ D) (hu : |u| ≤ D) (hv : |v| ≤ D)
    (hxy : |x-y| ≤ D*Δ) (huv : |u-v| ≤ D*Δ) :
    |x*u| ≤ 2*D^2 ∧ |x*u-y*v| ≤ 2*D^2*Δ := by
  constructor
  · rw [abs_mul]
    exact (mul_le_mul hx hu (abs_nonneg _) hD).trans (by nlinarith)
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hx huv (abs_nonneg _) hD)
    (mul_le_mul hxy hv (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem late_spin_entry (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i j : Fin 2) {b b' : ℝ} {n : Angle} (hz : activeSample k (b,n))
    (hz' : activeSample k (b',n)) (u v : Component) :
    let D := 128 * (energy k / radius k)^4
    let f := fun t => spinEntry c k i j t n u v
    |f b| ≤ 2*D^2 ∧ |f b-f b'| ≤ 2*D^2 * |b-b'| := by
  let D := 128 * (energy k / radius k)^4
  have hD : 0 ≤ D := by unfold D; positivity
  have hv (p q : Axis) :
      |spinVector c k i j b n p q| ≤ D ∧ |spinVector c k i j b' n p q| ≤ D ∧
        |spinVector c k i j b n p q - spinVector c k i j b' n p q| ≤ D * |b-b'| := by
    have hle (v : Space3) : |v q| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v q
    have h := late_spin_vector c hB hb hk hm i j hz hz' p
    have h' := late_spin_vector c hB hb hk hm i j hz' hz p
    exact ⟨(hle _).trans h.1,(hle _).trans h'.1,(hle (_-_)).trans h.2⟩
  rcases u with ⟨a,d⟩ | ⟨⟩ <;> rcases v with ⟨p,q⟩ | ⟨⟩
  · exact late_scalar_product hD (abs_nonneg _) (hv a p).1 (hv d q).1
      (hv d q).2.1 (hv a p).2.2 (hv d q).2.2
  · simp only [spinEntry,sub_zero,abs_zero]; constructor <;> positivity
  · simp only [spinEntry,sub_zero,abs_zero]; constructor <;> positivity
  · have hL : 1 ≤ energy k / radius k := by
      have h₀ : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
      exact (one_le_div h₀).mpr (by
        linarith [hardShiftMask_energyGap c hB hb hk hm,norm_nonneg (total k).2])
    have h₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)
    simp only [spinEntry,sub_self,abs_zero,abs_one]
    exact ⟨one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ h₁),by positivity⟩

theorem late_spin_product (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {k : Shell 3} (hk : massShell k) (hm : hardShiftMask c B (arguments k) ≠ 0)
    (i : Fin 2) {b b' : ℝ} {n : Angle} (hz : activeSample k (b,n))
    (hz' : activeSample k (b',n)) (u v : Spins 2) :
    let D := 8 * 128^4 * (energy k / radius k)^16
    let f := fun t => ∏ j : Fin 2, spinEntry c k i j t n (u j) (v j)
    |f b| ≤ D ∧ |f b-f b'| ≤ D * |b-b'| := by
  have h (j : Fin 2) := late_spin_entry c hB hb hk hm i j hz hz' (u j) (v j)
  have h' := late_spin_entry c hB hb hk hm i 1 hz' hz (u 1) (v 1)
  have hval := late_scalar_product (by positivity) (abs_nonneg _)
    (h 0).1 (h 1).1 h'.1 (h 0).2 (h 1).2
  rw [show 2 * (2 * (128 * (energy k / radius k)^4)^2)^2 =
    8 * 128^4 * (energy k / radius k)^16 by ring] at hval
  simpa only [Fin.prod_univ_two] using hval

end QG.Scalar.Scattering
