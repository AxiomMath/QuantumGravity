import QG.Scalar.Scattering.LateTime.Waves.LateArm

/-! Parametrize each observation date independently on the entire
half-line beyond the common polynomial waiting time. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel

theorem late_arm_date {H : ℕ} (hH : 0 < H) {a t : ℝ} (ha : 0 < a)
    (ht : a ^ (-((H*H : ℕ) : ℝ)) ≤ |t|) :
    ∃ σ ∈ Ioc (0 : ℝ) (a^H), |t| = (σ^H)⁻¹ := by
  rw [Real.rpow_neg ha.le,Real.rpow_natCast,pow_mul] at ht
  have ht₀ : 0 < |t| := (by positivity : 0 < ((a^H)^H)⁻¹).trans_le ht
  let σ := (|t|⁻¹) ^ (H : ℝ)⁻¹
  have hσ : 0 < σ := Real.rpow_pos_of_pos (inv_pos.mpr ht₀) _
  have he : σ^H = |t|⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.mpr ht₀.le) hH.ne'
  refine ⟨σ,⟨hσ,?_⟩,by rw [he,inv_inv]⟩
  apply le_of_pow_le_pow_left₀ hH.ne' (by positivity)
  rw [he]
  exact (inv_anti₀ (by positivity) ht).trans_eq (inv_inv _)

end QG.Scalar.Scattering
