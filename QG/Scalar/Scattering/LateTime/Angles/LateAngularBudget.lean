import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear
import QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice

/-! The uniform chart price is chosen before the aperture. On discarded
rows a finer rotation scale can pay for any fixed power of the aperture. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open private lateMany_mul_inv_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear
open private radial_price_small radial_price_gap from QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice

theorem late_angular_enlarge {α ε C : ℝ} {a b d : ℕ}
    (hε : ε ∈ Ioc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) ε) (hC : C*ε ≤ 1)
    (hd : a*b+1 ≤ d) : C/(ε^a)^b ≤ (α^d)⁻¹ := by
  rw [← pow_mul,div_eq_mul_inv]
  refine (lateMany_mul_inv_pow hε.1 hC _).trans (inv_anti₀ (pow_pos hα.1 _) ?_)
  exact (pow_le_pow_left₀ hα.1.le hα.2 _).trans (pow_le_pow_of_le_one hε.1.le hε.2 hd)

theorem late_angular_budget {C H M : ℝ} (hC : 1 ≤ C) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (a b d f : ℕ) :
    ∃ g r : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ α ∈ Ioc (0:ℝ) ε, ∀ η ∈ Ioc (0:ℝ) (α^r),
      ∃ P Q : ℝ, 1 ≤ P ∧ 1 ≤ Q ∧ C/(ε^25)^d ≤ P ∧ (ε^a)⁻¹ ≤ P ∧
        H/(ε^25)^f ≤ Q ∧ (α^b)⁻¹ ≤ Q ∧ 8*P^5 ≤ (ε^g)⁻¹ ∧
        32*P^9 ≤ (ε^g)⁻¹ ∧ M*Q^3*η ≤ ε := by
  let p := 25*d+1+a
  let q := 25*f+1+b
  refine ⟨p*9+1,q*3+2,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos,radial_price_small (zero_lt_one.trans_le hC),
    radial_price_small (zero_lt_one.trans_le hH),radial_price_small (show 0 < (32:ℝ) by norm_num),
    radial_price_small (show 0 < M+1 by linarith)] with ε hε hc hh h₃₂ hm α hα η hη
  have hα₁ := hα.2.trans hε.2
  let P := (ε^p)⁻¹
  let Q := (α^q)⁻¹
  have hP : 1 ≤ P := (one_le_inv₀ (pow_pos hε.1 _)).mpr (pow_le_one₀ hε.1.le hε.2)
  have hQ : 1 ≤ Q := (one_le_inv₀ (pow_pos hα.1 _)).mpr (pow_le_one₀ hα.1.le hα₁)
  have hbig : 32*P^9 ≤ (ε^(p*9+1))⁻¹ := by
    unfold P
    rw [inv_pow,← pow_mul]
    exact lateMany_mul_inv_pow hε.1 h₃₂ _
  refine ⟨P,Q,hP,hQ,late_angular_enlarge hε ⟨hε.1,le_rfl⟩ hc (by unfold p; omega),
    inv_anti₀ (pow_pos hε.1 _) (pow_le_pow_of_le_one hε.1.le hε.2 (by unfold p; omega)),
    late_angular_enlarge hε hα hh (by unfold q; omega),
    inv_anti₀ (pow_pos hα.1 _) (pow_le_pow_of_le_one hα.1.le hα₁ (by unfold q; omega)),
    ?_,hbig,?_⟩
  · exact (mul_le_mul (by norm_num : (8:ℝ) ≤ 32)
      (pow_le_pow_right₀ hP (by decide : 5 ≤ 9)) (by positivity) (by norm_num)).trans hbig
  have hmα : M*α ≤ 1 := (mul_le_mul (le_add_of_nonneg_right zero_le_one) hα.2
    hα.1.le (by positivity)).trans hm
  have hsmall : Q^3 * η ≤ α^2 := by
    unfold Q
    rw [inv_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hη.2 (by positivity [hα.1])).trans
      (radial_price_gap ⟨hα.1,hα₁⟩ le_rfl)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hsmall hM).trans ?_
  rw [pow_two,← mul_assoc]
  exact (mul_le_of_le_one_left hα.1.le hmα).trans hα.2

end QG.Scalar.Scattering
