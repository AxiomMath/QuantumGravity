import QG.Scalar.Scattering.LateTime.Groups.LateShellJet

/-! Log-mass leg derivatives in terms of the physical leg and its energy. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private late_shell_leg_norm from QG.Scalar.Scattering.LateTime.Groups.LateShellJet
open private shellAt_radial_explicit from QG.Scalar.Scattering.Radial.RadialChartDerivative

theorem late_group_leg (ϑ : Cutoff) (v : Space3) {n : ℕ} (q : Shell n) (i : Fin n) :
    let P := momentumAt ϑ v
    let p := fun y => shellAt q (massAt ϑ y) (P y) i
    ∀ y, HasDerivAt p (p y - (‖p y‖ / (P y).1) • v) y := by
  intro P p y
  let m := massAt ϑ y
  let E := (P y).1
  let a := ⟪v,q i⟫_ℝ
  have hE : 0 < E := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  have hEm : 0 < E + m := add_pos hE (massAt_pos ϑ y)
  have hp : p y = m • q i + (‖q i‖ + a / (E+m)) • v :=
    shellAt_radial_explicit ϑ v q i y
  have hnorm : ‖p y‖ = E * ‖q i‖ + a := late_shell_leg_norm ϑ v q y i
  have hscalar : ‖q i‖ + a / (E+m) - ‖p y‖ / E = -(a*m / (E*(E+m))) := by
    rw [hnorm]
    field_simp [hE.ne', hEm.ne']
    ring
  refine (hasDerivAt_shellAt_radial ϑ v q i y).congr_deriv ?_
  change m • q i - (a*m / (E*(E+m))) • v = p y - (‖p y‖ / E) • v
  calc
    _ = m • q i + (‖q i‖ + a/(E+m) - ‖p y‖/E) • v := by
      rw [hscalar, neg_smul, sub_eq_add_neg]
    _ = _ := by rw [sub_smul, ← add_sub_assoc, hp]

theorem late_group_speed (ϑ : Cutoff) (v : Space3) {n : ℕ} (q : Shell n) (i : Fin n) :
    let P := momentumAt ϑ v
    let p := fun y => shellAt q (massAt ϑ y) (P y) i
    ∀ y, ‖deriv p y‖ ≤ 2 * ‖p y‖ := by
  intro P p y
  have hv : ‖v‖ < (P y).1 := momentumAt_future ϑ v y
  have hE := (norm_nonneg v).trans_lt hv
  have hnonneg : 0 ≤ ‖p y‖ / (P y).1 := div_nonneg (norm_nonneg _) hE.le
  have h := late_group_leg ϑ v q i y
  change HasDerivAt p (p y - (‖p y‖ / (P y).1) • v) y at h
  rw [h.deriv]
  calc
    _ ≤ ‖p y‖ + ‖(‖p y‖ / (P y).1) • v‖ := norm_sub_le _ _
    _ = ‖p y‖ + (‖p y‖ / (P y).1) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hnonneg]
    _ ≤ ‖p y‖ + (‖p y‖ / (P y).1) * (P y).1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.le hnonneg)
    _ = 2 * ‖p y‖ := by rw [div_mul_cancel₀ _ hE.ne', two_mul]

end QG.Scalar.Scattering
