import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornJet
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSpin
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-! A proper common-plane frame for each noncollinear ordered pair of directions. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding
open scoped InnerProductSpace

open private vacancyFrameBasis vacancyFrameCross vacancyFrame_inner_eq_dot vacancyFrame_inner_cross
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-- Rational half-angle coordinates cover exactly the regular relative cosines. -/
theorem mixedRestBorn_exists_plane_parameter {b : ℝ} (hlo : -1 < b) (hhi : b < 1) :
    ∃ r > 0, b = (1 - r ^ 2) / MixedRestBornJet.diameter r ∧
      (2 * r / MixedRestBornJet.diameter r) ^ 2 + b ^ 2 = 1 := by
  let r := Real.sqrt ((1 - b) / (1 + b))
  have hp : 0 < (1 - b) / (1 + b) := div_pos (by linarith) (by linarith)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hrs : r ^ 2 = (1 - b) / (1 + b) := Real.sq_sqrt hp.le
  have hD : 0 < MixedRestBornJet.diameter r := by
    unfold MixedRestBornJet.diameter
    positivity
  have hb : b = (1 - r ^ 2) / MixedRestBornJet.diameter r := by
    apply (eq_div_iff hD.ne').mpr
    rw [MixedRestBornJet.diameter, hrs]
    field_simp [show 1 + b ≠ 0 by linarith]
    ring
  refine ⟨r, hr, hb, ?_⟩
  rw [hb]
  unfold MixedRestBornJet.diameter
  field_simp [show 1 + r ^ 2 ≠ 0 by positivity]
  ring

/-- An orientation-preserving isometry carrying the canonical rational
common plane to the two measured unit directions. -/
theorem mixedRestBorn_exists_common_plane (u v : Angle)
    (hlo : -1 < ⟪u.val, v.val⟫_ℝ) (hhi : ⟪u.val, v.val⟫_ℝ < 1) :
    ∃ (r : ℝ) (F : VacancyProperFrame), 0 < r ∧ F.rotation.val (axis 2) = u.val ∧
      F.rotation.val ((2 * r / MixedRestBornJet.diameter r) • axis 0 +
        ((1 - r ^ 2) / MixedRestBornJet.diameter r) • axis 2) = v.val := by
  let b := ⟪u.val, v.val⟫_ℝ
  obtain ⟨r, hr, hb, hcircle⟩ := mixedRestBorn_exists_plane_parameter hlo hhi
  let s := 2 * r / MixedRestBornJet.diameter r
  have hs : 0 < s := by
    unfold s MixedRestBornJet.diameter
    positivity
  let e := s⁻¹ • (v.val - b • u.val)
  let f := vacancyFrameCross u.val e
  have hu : ‖u.val‖ = 1 := by simp
  have hv : ‖v.val‖ = 1 := by simp
  have huu : ⟪u.val, u.val⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hvv : ⟪v.val, v.val⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hue : ⟪u.val, e⟫_ℝ = 0 := by
    simp [e, inner_sub_right, real_inner_smul_right, b]
  have heu : ⟪e, u.val⟫_ℝ = 0 := (real_inner_comm u.val e).trans hue
  have hw : ⟪v.val, u.val⟫_ℝ = b := real_inner_comm _ _
  have hee : ⟪e, e⟫_ℝ = 1 := by
    simp only [e, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, hvv, hw, huu]
    change s⁻¹ * (s⁻¹ * (1 - b * b) - b * (s⁻¹ * (b - b * 1))) = 1
    have hsc : s ^ 2 + b ^ 2 = 1 := hcircle
    field_simp [hs.ne']
    nlinarith only [hsc]
  have he : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hee
    nlinarith [norm_nonneg e]
  have huf : ⟪u.val, f⟫_ℝ = 0 := by
    rw [vacancyFrame_inner_eq_dot]
    exact dot_self_cross u.val.ofLp e.ofLp
  have hef : ⟪e, f⟫_ℝ = 0 := by
    rw [vacancyFrame_inner_eq_dot]
    exact dot_cross_self u.val.ofLp e.ofLp
  have hfu : ⟪f, u.val⟫_ℝ = 0 := (real_inner_comm u.val f).trans huf
  have hfe : ⟪f, e⟫_ℝ = 0 := (real_inner_comm e f).trans hef
  have hff : ⟪f, f⟫_ℝ = 1 := by
    rw [vacancyFrame_inner_eq_dot]
    change crossProduct u.val.ofLp e.ofLp ⬝ᵥ crossProduct u.val.ofLp e.ofLp = 1
    rw [cross_dot_cross, ← vacancyFrame_inner_eq_dot, ← vacancyFrame_inner_eq_dot,
      ← vacancyFrame_inner_eq_dot, ← vacancyFrame_inner_eq_dot, huu, hee, hue, heu]
    norm_num
  have hf : ‖f‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hff
    nlinarith [norm_nonneg f]
  let F : VacancyProperFrame := ⟨![e, f, u.val], by
    constructor
    · rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hu, he, hf, heu, hue, hef, hfe, huf, hfu]
    · rw [← vacancyFrame_inner_cross e f u.val, vacancyFrame_inner_eq_dot]
      change e.ofLp ⬝ᵥ crossProduct f.ofLp u.val.ofLp = 1
      rw [triple_product_permutation e.ofLp f.ofLp u.val.ofLp,
        ← vacancyFrame_inner_eq_dot]
      exact hff⟩
  refine ⟨r, F, hr, F.rotation_axis 2, ?_⟩
  rw [← hb, map_add, map_smul, map_smul, F.rotation_axis, F.rotation_axis]
  change s • e + b • u.val = v.val
  rw [show e = s⁻¹ • (v.val - b • u.val) from rfl, smul_smul, mul_inv_cancel₀ hs.ne',
    one_smul, sub_add_cancel]

end QG.Scalar.Scattering
