import QG.Scalar.Measurements.Area.Exterior.Generators
import QG.Scalar.Measurements.Area.Exterior.Legs

/-! Change of scale in the exact physical infrared moments. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.Scalar.Measurements.Area.LowBlock
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private theorem moment_prefactor {t r : ℝ} (ht : 0 < t) (k : ℕ) :
    t ^ (3/2 : ℝ) * ((t*r)^k / Real.sqrt (t*r)) =
      t^(k+1) * (r^k / Real.sqrt r) := by
  have htPow : t ^ (3/2 : ℝ) = t * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add ht, Real.rpow_one]
  rw [htPow, Real.sqrt_mul ht.le, mul_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev]
  have hs := (Real.sqrt_pos.mpr ht).ne'
  calc
    _ = (t^k * t * (r^k * (Real.sqrt r)⁻¹)) * (Real.sqrt t * (Real.sqrt t)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hs, mul_one]

private theorem whiteMomentGenerator_dilation {t : ℝ} (ht : 0 < t) (β : ℝ)
    (j : ModeIndex) (k : ℕ) :
    dilationFrame ht (whiteMomentGenerator β j k) =
      t^(k+1) • whiteMomentGenerator (β/t) j k := by
  apply Subtype.ext
  apply frameRep_ext
  refine (dilationFrame_rep ht _).trans
    ((dilate_congr_amp ht (whiteMomentGenerator_frameRep β j k)).trans ?_)
  have hSmul := frameRep_real_smul (t^(k+1)) (whiteMomentGenerator (β/t) j k)
  filter_upwards [hSmul, whiteMomentGenerator_frameRep (β/t) j k] with x hs hx
  rw [hs]
  funext i
  simp only [dilate, Pi.smul_apply, Complex.real_smul, hx]
  have hNorm : ‖t • x‖ = t * ‖x‖ := norm_smul_of_nonneg ht.le _
  have hDir : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
    rw [hNorm, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  have hCut : ‖t • x‖ ≤ β ↔ ‖x‖ ≤ β/t := by
    rw [hNorm, le_div_iff₀ ht, mul_comm]
  by_cases hb : ‖x‖ ≤ β/t
  · rw [ite_eq_left (hCut.mpr hb), ite_eq_left hb, hDir, hNorm,
      ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, moment_prefactor ht]
    push_cast
    ring
  · simp only [ite_eq_right (hb ∘ hCut.mp), ite_eq_right hb, mul_zero]

private theorem legAtOne_moment_cutoff {β : ℝ} (hβ : 2 ≤ β) (j : ModeIndex) (k : ℕ)
    (o : Option Component) {d : ℕ} (m : CartIndex d) :
    ⟪whiteMomentGenerator β j k, legAtOne o m⟫_ℝ =
      ⟪whiteMomentGenerator 2 j k, legAtOne o m⟫_ℝ := by
  rw [realFrame_inner_rep, realFrame_inner_rep]
  congr 1
  apply integral_congr_ae
  filter_upwards [whiteMomentGenerator_frameRep β j k, whiteMomentGenerator_frameRep 2 j k,
    legAtOne_frameRep o m] with x h₁ h₂ hLeg
  rw [h₁, h₂, hLeg]
  by_cases hx : ‖x‖ ≤ 2
  · simp only [ite_eq_left (hx.trans hβ), ite_eq_left hx]
  · have hZero : legProfile o m x = 0 := by
      by_contra hn
      exact hx (by simpa only [mul_one] using (legProfile_memBand hn).2)
    simp [hZero]

set_option backward.isDefEq.respectTransparency false in
/-- The physical packet's kth moment has exactly the factor t^(k+1)
in every row once the infrared cutoff contains the shell. -/
theorem shellLeg_moment {t β : ℝ} (ht : 0 < t) (hβ : 2*t ≤ β)
    (j : ModeIndex) (k : ℕ) (o : Option Component) {d : ℕ} (m : CartIndex d) :
    ⟪whiteMomentGenerator β j k, shellLeg ht o m⟫_ℝ =
      t^(k+1) * ⟪whiteMomentGenerator 2 j k, legAtOne o m⟫_ℝ := by
  calc
    _ = ⟪dilationFrame ht (whiteMomentGenerator β j k), dilationFrame ht (shellLeg ht o m)⟫_ℝ :=
      ((dilationFrame ht).inner_map_map _ _).symm
    _ = ⟪t^(k+1) • whiteMomentGenerator (β/t) j k, legAtOne o m⟫_ℝ := by
      rw [shellLeg_undoDilation, whiteMomentGenerator_dilation ht]
    _ = t^(k+1) * ⟪whiteMomentGenerator (β/t) j k, legAtOne o m⟫_ℝ :=
      real_inner_smul_left (whiteMomentGenerator (β/t) j k) (legAtOne o m) (t^(k+1))
    _ = _ := by rw [legAtOne_moment_cutoff ((le_div_iff₀ ht).mpr hβ)]

theorem shellLeg_radialMoment {t β : ℝ} (ht : 0 < t) (hβ : 2*t ≤ β)
    (j : ModeIndex) (k : ℕ) (o : Option Component) {d : ℕ} (m : CartIndex d) :
    ⟪radialMoment β k, whiteRadialEquiv (shellLeg ht o m) j⟫_ℝ =
      t^(k+1) * ⟪radialMoment 2 k, whiteRadialEquiv (legAtOne o m) j⟫_ℝ := by
  simpa only [whiteMomentGenerator_inner] using shellLeg_moment ht hβ j k o m

/-- Applying P preserves the scaled identity in precisely its retained rows
and orders. -/
theorem shellLeg_projectedMoment {t β : ℝ} (ht : 0 < t) (hβ : 2*t ≤ β)
    {j : ModeIndex} {k M : ℕ} (hj : momentRow M j) (hk : k ≤ M)
    (o : Option Component) {d : ℕ} (m : CartIndex d) :
    ⟪radialMoment β k, whiteRadialEquiv (whiteMomentProjection β M (shellLeg ht o m)) j⟫_ℝ =
      t^(k+1) * ⟪radialMoment 2 k, whiteRadialEquiv (legAtOne o m) j⟫_ℝ := by
  rw [← whiteMomentGenerator_inner, ← whiteMomentProjection_inner,
    whiteMomentProjection_generator hj hk]
  simpa only [whiteMomentGenerator_inner] using shellLeg_moment ht hβ j k o m

end QG.Scalar.Measurements.Area.Exterior
