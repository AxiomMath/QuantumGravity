import QG.Boson.Cut
import QG.Boson.StoneProduct

/-! Differentiating the Wick factor when the displacement, and hence all
three coefficients of its Wick polynomial, vary along a ray. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel

namespace Sectors
variable {H : Hilbert} (S : Sectors H)

theorem M_vac_pair (u v : realFrameSpace) :
    ⟪S.M v S.vac,S.M u S.vac⟫_ℂ = gaussFactor (u-v) := by
  unfold gaussFactor
  rw [← S.M_expect, ← (S.M v).inner_map_map S.vac (S.M (u-v) S.vac), S.M_add, add_sub_cancel]

theorem expVec_M (u : realFrameSpace) :
    S.expVec (configuration u) = (gaussFactor u)⁻¹ • S.M u S.vac := by
  rw [M, vac, S.displacement_vac (config_valid u), config_pair, real_inner_self_eq_norm_sq,
    gaussFactor, inv_smul_smul₀ (Complex.exp_ne_zero _)]

end Sectors

namespace Shear
variable {c : Constants} {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

private theorem fourier_ray (d u : realFrameSpace) :
    HasDerivAt (fun t : ℝ => (a.form (t • d)).fourier u)
      (gaussFactor u * -((3 * a.A d u u : ℝ) : ℂ)) 0 := by
  have he (t : ℝ) : (a.form (t • d)).fourier u = gaussFactor u *
      ((t : ℂ) ^ 3 * (a.form d).r - Complex.I * ((t : ℂ) ^ 2 * (a.form d).L u)
        - (t : ℂ) * (a.form d).B u u) := by
    obtain ⟨hb,hl,hr⟩ := a.moment_coeff t d u u
    rw [WickForm.fourier, hb, hr, hl, smul_apply, smul_eq_mul]
    push_cast
    rfl
  simp_rw [he]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hd := ((((ht.pow 3).mul_const ((a.form d).r : ℂ)).sub
    (((ht.pow 2).mul_const ((a.form d).L u : ℂ)).const_mul Complex.I)).sub
    (ht.mul_const ((a.form d).B u u : ℂ))).const_mul (gaussFactor u)
  simpa only [Complex.ofReal_zero, Nat.reduceSub, pow_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, zero_sub, neg_zero, one_mul, form_B, Pi.sub_apply, Pi.pow_apply] using! hd

theorem twist_M_derivative (d u v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => ⟪S.M v S.vac,a.twist S b (t • d) (S.M u S.vac)⟫_ℂ)
      (Complex.I * (3 / (c.hbar : ℂ)) * a.A d (u-v) (u-v) * gaussFactor (u-v)) 0 := by
  let r := -1 / c.hbar
  have hd := ((a.fourier_ray d (u-v)).const_mul (Complex.I * (r : ℂ))).const_add
    (gaussFactor (u-v))
  rw [show Complex.I * (r : ℂ) * (gaussFactor (u-v) * -((3 * a.A d (u-v) (u-v) : ℝ) : ℂ)) =
      Complex.I * (3 / (c.hbar : ℂ)) * a.A d (u-v) (u-v) * gaussFactor (u-v) by
    dsimp only [r]
    push_cast
    ring] at hd
  refine weak_taylor (C := 2 * r ^ 2 * (a.form d).moment b) hd ?_
  filter_upwards [(continuous_abs.tendsto (0:ℝ)).eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
  change ‖⟪S.M v S.vac, (a.form (t • d)).action S b r (S.M u S.vac)⟫_ℂ -
    (gaussFactor (u-v) + Complex.I * (r : ℂ) * (a.form (t • d)).fourier (u-v))‖ ≤ _
  rw [WickForm.M_pair, ← sub_sub, mul_assoc (2 * r ^ 2)]
  exact ((a.form (t • d)).remainder S b (u-v) r).trans (mul_le_mul_of_nonneg_left
    (a.moment_small b (le_of_lt ht) d) (by positivity))

theorem twist_derivative (d u v : realFrameSpace) :
    HasDerivAt (fun t : ℝ => ⟪S.expVec (configuration v),
      a.twist S b (t • d) (S.expVec (configuration u))⟫_ℂ)
      (Complex.I * (3 / (c.hbar : ℂ)) * a.A d (u-v) (u-v) *
        Complex.exp (pairAmp (configuration v) (configuration u))) 0 := by
  rw [← S.coherent_pair (config_valid v) (config_valid u)]
  simp only [S.expVec_M, map_smul, inner_smul_left]
  simp only [inner_smul_right, S.M_vac_pair]
  have hd := ((a.twist_M_derivative S b d u v).const_mul (gaussFactor u)⁻¹).const_mul
    (conj (gaussFactor v)⁻¹)
  convert hd using 1
  ring

theorem twist_local (d u : realFrameSpace) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      ‖a.twist S b (t • d) (S.expVec (configuration u)) - S.expVec (configuration u)‖ ≤
        C * |t| := by
  let r := -1 / c.hbar
  refine ⟨‖(gaussFactor u)⁻¹‖ * (Real.sqrt ((a.form d).moment b) * |r|), ?_⟩
  filter_upwards [(continuous_abs.tendsto (0:ℝ)).eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
  rw [S.expVec_M, map_smul, ← smul_sub, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((a.form (t • d)).orbit_bound S b u r).trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (a.moment_small b (le_of_lt ht) d))
    (abs_nonneg r)).trans_eq ?_
  rw [Real.sqrt_mul ((a.form d).moment_nonneg b), Real.sqrt_sq_eq_abs, mul_right_comm]

end Shear
end QG.Boson
