import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.Radial.RadialNonstationary

/-! Log-mass derivatives of the reconstructed physical leg at fixed space total. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private theorem shellAt_radial_explicit (ϑ : Cutoff) (v : Space3)
    {n : ℕ} (q : Shell n) (j : Fin n) (y : ℝ) :
    shellAt q (massAt ϑ y) (momentumAt ϑ v y) j =
      massAt ϑ y • q j + (‖q j‖ + ⟪v,q j⟫_ℝ / ((momentumAt ϑ v y).1 + massAt ϑ y)) • v := by
  let m := massAt ϑ y
  let E := (momentumAt ϑ v y).1
  have hm : 0 < m := massAt_pos ϑ y
  have hE : 0 < E := (norm_nonneg _).trans_lt (momentumAt_future ϑ v y)
  simp only [shellAt, boostTo, invariantMass_momentumAt, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, nullVec, real_inner_smul_right]
  change m • q j + ((m*‖q j‖ + m*⟪v,q j⟫_ℝ/(E+m))/m) • v =
    m • q j + (‖q j‖ + ⟪v,q j⟫_ℝ/(E+m)) • v
  congr 2
  field_simp [hm.ne', (add_pos hE hm).ne']

theorem hasDerivAt_shellAt_radial (ϑ : Cutoff) (v : Space3) {n : ℕ}
    (q : Shell n) (j : Fin n) (y : ℝ) :
    let m := massAt ϑ y
    let E := (momentumAt ϑ v y).1
    HasDerivAt (fun z => shellAt q (massAt ϑ z) (momentumAt ϑ v z) j)
      (m • q j - (⟪v,q j⟫_ℝ * m / (E*(E+m))) • v) y := by
  let M := massAt ϑ
  let E := fun z => (momentumAt ϑ v z).1
  let B := ⟪v,q j⟫_ℝ
  have hM : HasDerivAt M (M y) y := (Real.hasDerivAt_exp y).const_mul ϑ.massUnit
  have hE : 0 < E y := (norm_nonneg _).trans_lt (momentumAt_future ϑ v y)
  have hpos : 0 < E y + M y := add_pos hE (massAt_pos ϑ y)
  have h := (hasDerivAt_const y B).div
    ((hasDerivAt_momentumAt_energy ϑ v y).add hM) hpos.ne'
  have hval : (0*(E y+M y) - B*(M y^2/E y+M y))/(E y+M y)^2 =
      -(B*M y/(E y*(E y+M y))) := by
    field_simp [hE.ne', hpos.ne']
    ring
  change HasDerivAt (fun z => B/(E z+M z))
    ((0*(E y+M y) - B*(M y^2/E y+M y))/(E y+M y)^2) y at h
  rw [hval] at h
  have hh := (hM.smul_const (q j)).add ((h.const_add ‖q j‖).smul_const v)
  simp only [neg_smul, ← sub_eq_add_neg] at hh
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact shellAt_radial_explicit ϑ v q j z

/-- This log-mass directional derivative costs at most twice the rest-scaled
leg length, including arbitrarily boosted compact cuts. -/
theorem norm_deriv_shellAt_radial_le (ϑ : Cutoff) (v : Space3) {n : ℕ}
    (q : Shell n) (j : Fin n) (y : ℝ) :
    ‖deriv (fun z => shellAt q (massAt ϑ z) (momentumAt ϑ v z) j) y‖ ≤
      2 * massAt ϑ y * ‖q j‖ := by
  let m := massAt ϑ y
  let E := (momentumAt ϑ v y).1
  have hm : 0 < m := massAt_pos ϑ y
  have hv : ‖v‖ < E := momentumAt_future ϑ v y
  have hE : 0 < E := (norm_nonneg _).trans_lt hv
  have hden : 0 < E*(E+m) := mul_pos hE (add_pos hE hm)
  rw [(hasDerivAt_shellAt_radial ϑ v q j y).deriv]
  change ‖m • q j - (⟪v,q j⟫_ℝ * m / (E*(E+m))) • v‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hm.le, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hden, abs_of_pos hm]
  have hrat : |⟪v,q j⟫_ℝ| * m / (E*(E+m)) * ‖v‖ ≤ m*‖q j‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hi := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v (q j)) hm.le) (norm_nonneg v)
    have hv2 : ‖v‖*‖v‖ ≤ E*(E+m) :=
      mul_le_mul hv.le (hv.le.trans (le_add_of_nonneg_right hm.le)) (norm_nonneg _) hE.le
    exact hi.trans (by
      calc
        _ = (m*‖q j‖)*(‖v‖*‖v‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (by positivity))
  linarith

end QG.Scalar.Scattering
