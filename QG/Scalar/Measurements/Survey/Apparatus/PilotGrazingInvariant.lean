import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingHamilton

/-! Conservation of squared angular momentum on the original ray. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false

/-- Cartesian squared angular momentum, given by the Gram determinant. -/
def pilotGrazingMomentumSq (y p : Space3) : ℝ :=
  ‖y‖ ^ 2 * ‖p‖ ^ 2 - ⟪y, p⟫_ℝ ^ 2

theorem pilotGrazingMomentumSq_eq {y p : Space3} (hy : y ≠ 0) :
    pilotGrazingMomentumSq y p = ‖y‖ ^ 2 * ‖grazingAngularPart y p‖ ^ 2 := by
  rw [pilotGrazingMomentumSq, grazingAngularPart_norm_sq hy p, grazingUnitRadius, real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hy]

/-- The canonical squared launch sine at any date with nonzero radius and carrier. -/
theorem pilotGrazingMomentumSq_sine {y p : Space3} (hy : y ≠ 0) (hp : p ≠ 0) :
    pilotGrazingMomentumSq y p =
      (‖y‖ * ‖p‖) ^ 2 * (1 - (⟪y,p⟫_ℝ / (‖y‖ * ‖p‖)) ^ 2) := by
  rw [pilotGrazingMomentumSq]
  field_simp [norm_ne_zero_iff.mpr hy, norm_ne_zero_iff.mpr hp]

/-- The Gram determinant is constant when the radial shift has its
Hamiltonian pair of opposite diagonal entries. -/
private theorem momentumSq_hasDerivAt {y p : ℝ → Space3} {a d c t : ℝ}
    (hy : HasDerivAt y (a • p t - c • y t) t)
    (hp : HasDerivAt p (d • y t + c • p t) t) :
    HasDerivAt (fun t => pilotGrazingMomentumSq (y t) (p t)) 0 t := by
  unfold pilotGrazingMomentumSq
  refine ((hy.norm_sq.mul hp.norm_sq).sub ((hy.inner ℝ hp).pow 2)).congr_deriv ?_
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (p t) (y t)]
  ring

/-- Conservation along the canonical ray on any interval in the open radial annulus. -/
theorem pilotGrazing_ray_momentumSq
    {g : Metric4} {v V : ℝ → ℝ → ℝ} {T lo hi : ℝ} {y p : ℝ → Space3}
    (ray : ScalarModel.Stations.ray g 0 T y p) (hlo : 0 ≤ lo)
    (symbol : ∀ t ∈ Icc 0 T, ∀ z : Space3, ‖z‖ ∈ Ioo lo hi →
      ∀ q, ScalarModel.Stations.coneFrequency g t z q = pilotRadialCone v V t z q)
    (annulus : ∀ t ∈ Icc 0 T, ‖y t‖ ∈ Ioo lo hi)
    (smooth : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (v t) ‖y t‖ ∧
      DifferentiableAt ℝ (V t) ‖y t‖) :
    ∀ t ∈ Icc 0 T, pilotGrazingMomentumSq (y t) (p t) = pilotGrazingMomentumSq (y 0) (p 0) := by
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun t => pilotGrazingMomentumSq (y t) (p t)) 0 t := by
    have hy : y t ≠ 0 := norm_pos_iff.mp (hlo.trans_lt (annulus t ht).1)
    obtain ⟨hdy, hdp⟩ := pilotGrazing_ray_equations ray symbol ht hy
      (annulus t ht) (smooth t ht).1 (smooth t ht).2
    exact momentumSq_hasDerivAt (a := v t ‖y t‖ / ‖p t‖) (c := V t ‖y t‖ / ‖y t‖)
      (hdy.congr_deriv (by simp only [grazingUnitRadius, smul_smul, div_eq_mul_inv]))
      (hdp.congr_deriv (by rw [grazingUnitRadius, smul_smul]))
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hD s hs).hasDerivWithinAt) (C := 0)
    (fun _ _ => le_of_eq (norm_zero (E := ℝ))) t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

end QG.Scalar.Laboratory.NativePilotAdmission
