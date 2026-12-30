import QG.Canonical.HardShift
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

/-! The physical spatial representative of the boosted null screen
preserves its Euclidean inner product. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem hardShift_screenMinkowski (P : Four) (hP : ‖P.2‖ < P.1)
    {k v : Space3} (hv : ⟪k,v⟫_ℝ = 0) :
    ⟪(boostTo P (nullVec k)).2, (boostTo P (0,v)).2⟫_ℝ =
      (boostTo P (nullVec k)).1 * (boostTo P (0,v)).1 := by
  have h := boostTo_preserves_minkowski P hP (nullVec k) (0,v)
  change -(boostTo P (nullVec k)).1 * (boostTo P (0,v)).1 +
    ⟪(boostTo P (nullVec k)).2, (boostTo P (0,v)).2⟫_ℝ = -‖k‖ * 0 + ⟪k,v⟫_ℝ at h
  linarith only [h, hv]

private theorem hardShift_nullBoostEnergy_pos (P : Four) (hP : ‖P.2‖ < P.1)
    {k : Space3} (hk : k ≠ 0) : 0 < (boostTo P (nullVec k)).1 := by
  change 0 < (P.1 * ‖k‖ + ⟪P.2,k⟫_ℝ) / invariantMass P
  apply div_pos _ (invariantMass_pos_of_future P hP)
  have h : ‖P.2‖ * ‖k‖ < P.1 * ‖k‖ :=
    mul_lt_mul_of_pos_right hP (norm_pos_iff.mpr hk)
  linarith only [h, neg_le_of_abs_le (abs_real_inner_le_norm P.2 k)]

theorem hardShift_screenBoost_transverse (P : Four) (hP : ‖P.2‖ < P.1)
    {k v : Space3} (hv : ⟪k,v⟫_ℝ = 0) :
    ⟪(boostTo P (nullVec k)).2, screenBoost P (nullVec k) v⟫_ℝ = 0 := by
  change ⟪(boostTo P (nullVec k)).2, (boostTo P (0,v)).2 -
    ((boostTo P (0,v)).1 / (boostTo P (nullVec k)).1) • (boostTo P (nullVec k)).2⟫_ℝ = 0
  rw [inner_sub_right, real_inner_smul_right, hardShift_screenMinkowski P hP hv,
    real_inner_self_eq_norm_sq, ← boostTo_null_energy P hP k]
  field_simp
  ring

theorem hardShift_screenBoost_inner (P : Four) (hP : ‖P.2‖ < P.1)
    {k v w : Space3} (hk : k ≠ 0) (hv : ⟪k,v⟫_ℝ = 0) (hw : ⟪k,w⟫_ℝ = 0) :
    ⟪screenBoost P (nullVec k) v, screenBoost P (nullVec k) w⟫_ℝ = ⟪v,w⟫_ℝ := by
  let p := boostTo P (nullVec k)
  let y := boostTo P (0,v)
  let z := boostTo P (0,w)
  have hq : ⟪p.2, y.2⟫_ℝ = p.1 * y.1 := hardShift_screenMinkowski P hP hv
  have hfirst : ⟪y.2, p.2⟫_ℝ = p.1 * y.1 := (real_inner_comm _ _).trans hq
  have htrans : ⟪p.2, z.2 - (z.1 / p.1) • p.2⟫_ℝ = 0 :=
    hardShift_screenBoost_transverse P hP hw
  change ⟪y.2 - (y.1 / p.1) • p.2, z.2 - (z.1 / p.1) • p.2⟫_ℝ = ⟪v,w⟫_ℝ
  rw [inner_sub_left, real_inner_smul_left, htrans, mul_zero, sub_zero,
    inner_sub_right, real_inner_smul_right, hfirst]
  have hp : p.1 ≠ 0 := (hardShift_nullBoostEnergy_pos P hP hk).ne'
  rw [show z.1 / p.1 * (p.1 * y.1) = z.1 * y.1 by field_simp]
  have h := boostTo_preserves_minkowski P hP (0,v) (0,w)
  change -y.1 * z.1 + ⟪y.2,z.2⟫_ℝ = -0 * 0 + ⟪v,w⟫_ℝ at h
  linarith only [h, mul_comm z.1 y.1]

theorem hardShift_screenBoost_norm (P : Four) (hP : ‖P.2‖ < P.1)
    {k v : Space3} (hk : k ≠ 0) (hv : ⟪k,v⟫_ℝ = 0) :
    ‖screenBoost P (nullVec k) v‖ = ‖v‖ := by
  have h := hardShift_screenBoost_inner P hP hk hv hv
  simp only [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end QG.Scalar.Scattering
