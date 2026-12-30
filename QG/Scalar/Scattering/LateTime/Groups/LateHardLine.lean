import QG.Scalar.Scattering.LateTime.Groups.LateHardBox
import QG.Scalar.Scattering.LateTime.Groups.LateRadialBand

/-! Dilation prices for the two external jets, including the full
two-unit enlargement needed for the principal value tails. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem late_hard_line (ϑ : Cutoff) {R a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (v : Space3) {f : ℝ → ℂ} (h : ContDiff ℝ 1 f)
    (hf : ∀ y, (f y ≠ 0 → ‖v‖ ≤ R ∧ |y| ≤ R) ∧ ‖f y‖ ≤ R ∧ ‖deriv f y‖ ≤ R) :
    let g : ℝ → ℂ := fun y => ((a * Real.sqrt a)⁻¹ : ℝ) * f (y - Real.log a)
    let E := (R^2 + massAt ϑ (R+2)^2).sqrt
    let M := if ‖a • v‖ ≤ R then R / a^2 else 0
    ContDiff ℝ 1 g ∧ (∀ y ∉ Icc (-R + Real.log a) (R + Real.log a), g y = 0) ∧
      (g = 0 ∨ ∀ y ∈ Icc (-R + Real.log a - 2) (R + Real.log a + 2),
        a * massAt ϑ (-R-2) ≤ massAt ϑ y ∧ (momentumAt ϑ (a • v) y).1 ≤ E ∧
        ‖g y‖ ≤ M ∧ ‖deriv g y‖ ≤ M) := by
  intro g E M
  have ha₀ := ha.1
  have hdiff : ContDiff ℝ 1 g := contDiff_const.mul (h.comp (contDiff_id.sub contDiff_const))
  refine ⟨hdiff,?_,or_iff_not_imp_left.mpr ?_⟩
  · intro y hy
    have hz : f (y - Real.log a) = 0 := by
      by_contra hne
      obtain ⟨hl,hu⟩ := abs_le.mp ((hf _).1 hne).2
      exact hy ⟨by linarith,by linarith⟩
    simp only [g,hz,mul_zero]
  intro hg
  have hv : ‖a • v‖ ≤ R := by
    by_contra! hgt
    apply hg
    funext y
    have hz : f (y - Real.log a) = 0 := by
      by_contra hne
      apply hgt.not_ge
      rw [norm_smul,Real.norm_of_nonneg ha₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans ((hf _).1 hne).1
    simp [g,hz]
  have hprice {z : ℂ} (hz : ‖z‖ ≤ R) :
      ‖(((a * Real.sqrt a)⁻¹ : ℝ) : ℂ) * z‖ ≤ M := by
    have hs : a ≤ Real.sqrt a :=
      (Real.le_sqrt ha₀.le ha₀.le).mpr (by nlinarith [ha.2])
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      show M = R/a^2 from ite_eq_left hv,div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (by positivity) (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hs ha₀.le))
      hz (norm_nonneg _) (by positivity)
  intro y hy
  have hmono : Monotone (massAt ϑ) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) ϑ.massUnit_pos.le
  have hlo : -R - 2 + Real.log a ≤ y := by linarith [hy.1]
  have hup : y ≤ R + 2 + Real.log a := by linarith [hy.2]
  have hm := hmono hlo
  rw [massAt_add_log ϑ ha₀] at hm
  have hm' := hmono hup
  rw [massAt_add_log ϑ ha₀] at hm'
  have hmass := hm'.trans (mul_le_of_le_one_left (massAt_pos ϑ _).le ha.2)
  have hderiv : HasDerivAt g
      (((a * Real.sqrt a)⁻¹ : ℝ) * deriv f (y - Real.log a)) y := by
    have hinner := (hasDerivAt_id' y).sub_const (Real.log a)
    have hh := (h.differentiable (by norm_num) (y - Real.log a)).hasDerivAt
    simpa only [Function.comp_def,one_smul] using
      (hh.scomp y hinner).const_mul (((a * Real.sqrt a)⁻¹ : ℝ) : ℂ)
  refine ⟨hm, Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (pow_le_pow_left₀ (massAt_pos ϑ _).le hmass 2)),hprice (hf _).2.1,?_⟩
  rw [hderiv.deriv]
  exact hprice (hf _).2.2

end QG.Scalar.Scattering
