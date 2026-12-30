import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

/-! Independence of the conformally weighted radial momentum from the
choice of regular scalar solve on one datum. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_pos tensor_radial_form from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private radial_weighted_momentum_data from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private def weightedMomentum (q : Amp) (a : Aux) (ψ : ℝ → ℝ) (x : Space3) : Mat3 :=
  ψ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a x

private theorem weightedMomentum_axis {q : Amp} {a : Aux} {ψ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    weightedMomentum q a ψ (radialPoint r) 1 1 = radialAngularMomentum q a ψ r := by
  simp only [weightedMomentum, radialAngularMomentum, norm_radialPoint_of_pos hr,
    Matrix.smul_apply, smul_eq_mul]

private theorem weightedMomentum_smooth {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) (hS : ScalarOnly (toEnergy units q)) :
    MatSmooth 1 (weightedMomentum q a ψ) := by
  unfold weightedMomentum
  rw [scalar_momentum_longitudinal _ hS]
  exact (radial_weighted_momentum_data h hS).1

/-- The common momentum source fixes the angular entry at every positive
radius. The regular spatial representative makes the difference of the
two cubic fluxes vanish at the origin. -/
theorem regularSolve_radialAngularMomentum_eq {q : Amp} {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q) {r : ℝ} (hr : 0 < r) :
    radialAngularMomentum q a₁ ψ₁ r = radialAngularMomentum q a₂ ψ₂ r := by
  let b₁ := radialAngularMomentum q a₁ ψ₁
  let b₂ := radialAngularMomentum q a₂ ψ₂
  let F (s : ℝ) := s ^ 3 *
    (weightedMomentum q a₁ ψ₁ (radialPoint s) 1 1 - weightedMomentum q a₂ ψ₂ (radialPoint s) 1 1)
  have hPath : ContDiff ℝ 1 radialPoint := contDiff_id.smul contDiff_const
  have hFc : ContDiff ℝ 1 F := (contDiff_id.pow 3).mul
    ((((weightedMomentum_smooth h₁ hS) 1 1).comp hPath).sub
      (((weightedMomentum_smooth h₂ hS) 1 1).comp hPath))
  have hF₀ : F 0 = 0 := by simp [F]
  have hF' (s : ℝ) (hs : 0 < s) : HasDerivAt F 0 s := by
    have h := (regularSolve_positive_radius_fluxes h₁ hS hq hs).2.sub
      (regularSolve_positive_radius_fluxes h₂ hS hq hs).2
    rw [sub_self] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    dsimp only [F]
    rw [weightedMomentum_axis ht, weightedMomentum_axis ht, mul_sub]
    rfl
  obtain ⟨s, hs, hSlope⟩ := exists_deriv_eq_slope F hr hFc.continuous.continuousOn
    (hFc.differentiable one_ne_zero).differentiableOn
  rw [(hF' s hs.1).deriv, hF₀, sub_zero, sub_zero] at hSlope
  have hFzero : F r = 0 := (div_eq_zero_iff.mp hSlope.symm).resolve_right hr.ne'
  have hDiff : r ^ 3 * (b₁ r - b₂ r) = 0 := by
    simpa only [F, weightedMomentum_axis hr] using hFzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (pow_ne_zero _ hr.ne'))

private theorem weightedMomentum_rotate {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    weightedMomentum q a ψ (U x) =
      (SpatialSimilarity.mk U 1 one_pos 0).mat (weightedMomentum q a ψ x) := by
  have h₁ := conformal_momentum_covariance h.2.1 h.1 hS
    (fun x => (h.2.2.1 x).2.1) (fun x => (h.2.2.1 x).1.le)
    (fun U x => (radial_scalar_fields hq U x).1) (fun U x => (radial_scalar_fields hq U x).2) U x
  simp only [weightedMomentum, U.norm_map, SpatialSimilarity.mat_smul, h₁]

/-- The whole conformally weighted momentum tensor agrees away from the
centre, because its trace-free radial form is fixed by the angular entry. -/
theorem regularSolve_weightedMomentum_eq {q : Amp} {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q) {x : Space3} (hx : x ≠ 0) :
    (ψ₁ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a₁ x : Mat3) =
      ψ₂ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a₂ x := by
  change weightedMomentum q a₁ ψ₁ x = weightedMomentum q a₂ ψ₂ x
  rw [tensor_radial_form (weightedMomentum_rotate h₁ hS hq) (fun x => (h₁.2.2.1 x).2.2.1) hx,
    tensor_radial_form (weightedMomentum_rotate h₂ hS hq) (fun x => (h₂.2.2.1 x).2.2.1) hx,
    weightedMomentum_axis (norm_pos_iff.mpr hx), weightedMomentum_axis (norm_pos_iff.mpr hx),
    regularSolve_radialAngularMomentum_eq h₁ h₂ hS hq (norm_pos_iff.mpr hx)]

/-- Continuity of the regular spatial tensors supplies their agreement
at the origin as well. -/
theorem regularSolve_weightedMomentum_eq_everywhere {q : Amp}
    {a₁ a₂ : Aux} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : regularSolve q a₁ ψ₁) (h₂ : regularSolve q a₂ ψ₂)
    (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q) (x : Space3) :
    (ψ₁ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a₁ x : Mat3) =
      ψ₂ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a₂ x := by
  change weightedMomentum q a₁ ψ₁ x = weightedMomentum q a₂ ψ₂ x
  ext i j
  have hEq := Continuous.ext_on (dense_compl_singleton (0 : Space3))
    (((weightedMomentum_smooth h₁ hS) i j).continuous)
    (((weightedMomentum_smooth h₂ hS) i j).continuous) (fun y hy =>
      congrArg (fun M : Mat3 => M i j) (regularSolve_weightedMomentum_eq h₁ h₂ hS hq hy))
  exact congrFun hEq x

end QG.Scalar.Geometry
