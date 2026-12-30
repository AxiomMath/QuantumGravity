import QG.Scalar.Scattering.Shifts.HardShiftTransport

/-! Linear realization of the lower shift on the transverse screen.
Projection in the Cartesian columns makes the uniform coefficient
bound independent of the three boosts. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private def hardShiftScreenLinear (P : Four) (hP : P ∈ futureCone) (q : Four) :
    Space3 →ₗ[ℝ] Space3 :=
  let A := (pairBoost P hP).L.toLinearMap.comp (LinearMap.inr ℝ ℝ Space3)
  let B := (LinearMap.fst ℝ ℝ Space3).comp A
  (LinearMap.snd ℝ ℝ Space3).comp A -
    (((boostTo P q).1)⁻¹ • B).smulRight (boostTo P q).2

private theorem hardShiftScreenLinear_apply (P : Four) (hP : P ∈ futureCone)
    (q : Four) (u : Space3) : hardShiftScreenLinear P hP q u = screenBoost P q u := by
  change (boostTo P (0,u)).2 - ((boostTo P q).1⁻¹ * (boostTo P (0,u)).1) •
    (boostTo P q).2 = _
  rw [mul_comm, ← div_eq_mul_inv]
  rfl

private def hardShiftTurnLinear (a b : Space3) : Space3 →ₗ[ℝ] Space3 :=
  let T := (innerSL ℝ a).toLinearMap.smulRight b - (innerSL ℝ b).toLinearMap.smulRight a
  LinearMap.id + T + (1 + ⟪a,b⟫_ℝ)⁻¹ • (T.comp T)

private theorem hardShiftTurnLinear_apply (a b u : Space3) :
    hardShiftTurnLinear a b u = turn a b u := rfl

private theorem hardShift_reverse_cone (S : Four) (hS : S ∈ futureCone) :
    (S.1,-S.2) ∈ futureCone := by
  change ‖-S.2‖ < S.1
  rw [norm_neg]
  exact hS

def hardShiftTransportLinear (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) :
    Space3 →ₗ[ℝ] Space3 :=
  let a := restLeg S n₀.val j
  let b := restLeg Q n.val j
  (hardShiftScreenLinear P hP (boostTo Q b)).comp
    ((hardShiftScreenLinear Q hQ b).comp ((hardShiftTurnLinear n₀.val n.val).comp
      (hardShiftScreenLinear (S.1,-S.2) (hardShift_reverse_cone S hS) (boostTo S a))))

theorem hardShiftTransportLinear_apply (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) (v : Space3) :
    hardShiftTransportLinear S Q P hS hQ hP n₀ n j v = hardShiftTransport S Q P n₀ n j v := by
  simp only [hardShiftTransportLinear, LinearMap.comp_apply, hardShiftScreenLinear_apply,
    hardShiftTurnLinear_apply, hardShiftTransport]

def hardShiftScreenProjection (p : Space3) : Space3 →ₗ[ℝ] Space3 :=
  LinearMap.id - ((‖p‖^2)⁻¹ • (innerSL ℝ p).toLinearMap).smulRight p

theorem hardShiftScreenProjection_apply (p u : Space3) :
    hardShiftScreenProjection p u = u - (⟪p,u⟫_ℝ / ‖p‖^2) • p := by
  change u - ((‖p‖^2)⁻¹ * ⟪p,u⟫_ℝ) • p = _
  rw [mul_comm, ← div_eq_mul_inv]

theorem hardShiftScreenProjection_orthogonal {p : Space3} (hp : p ≠ 0) (u : Space3) :
    ⟪p,hardShiftScreenProjection p u⟫_ℝ = 0 := by
  rw [hardShiftScreenProjection_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hp)), sub_self]

theorem hardShiftScreenProjection_norm_le (p u : Space3) :
    ‖hardShiftScreenProjection p u‖ ≤ ‖u‖ := by
  by_cases hp : p = 0
  · rw [hp, hardShiftScreenProjection_apply, smul_zero, sub_zero]
  · have he : u = hardShiftScreenProjection p u + (⟪p,u⟫_ℝ / ‖p‖^2) • p := by
      rw [hardShiftScreenProjection_apply, sub_add_cancel]
    have ho : ⟪hardShiftScreenProjection p u,(⟪p,u⟫_ℝ / ‖p‖^2) • p⟫_ℝ = 0 := by
      have hh : ⟪hardShiftScreenProjection p u,p⟫_ℝ = 0 := calc
        _ = ⟪p,hardShiftScreenProjection p u⟫_ℝ := real_inner_comm _ _
        _ = 0 := hardShiftScreenProjection_orthogonal hp u
      rw [real_inner_smul_right, hh, mul_zero]
    have hs := norm_add_sq_real (hardShiftScreenProjection p u) ((⟪p,u⟫_ℝ / ‖p‖^2) • p)
    rw [← he, ho] at hs
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hs, sq_nonneg ‖(⟪p,u⟫_ℝ / ‖p‖^2) • p‖])

def hardShiftProjectedTransport (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) :
    Space3 →ₗ[ℝ] Space3 :=
  (hardShiftTransportLinear S Q P hS hQ hP n₀ n j).comp
    (hardShiftScreenProjection (boostTo S (restLeg S n₀.val j)).2)

theorem hardShift_projectedTransport_screen (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) (v : Space3)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0) (hp : (boostTo S (restLeg S n₀.val j)).2 ≠ 0) :
    ‖hardShiftProjectedTransport S Q P hS hQ hP n₀ n j v‖ ≤ ‖v‖ ∧
      ⟪(boostTo P (boostTo Q (restLeg Q n.val j))).2,
        hardShiftProjectedTransport S Q P hS hQ hP n₀ n j v⟫_ℝ = 0 := by
  have h := hardShift_transport_screen S Q P hS hQ hP n₀ n j
    (hardShiftScreenProjection (boostTo S (restLeg S n₀.val j)).2 v) hc
    (hardShiftScreenProjection_orthogonal hp v)
  simp only [hardShiftProjectedTransport, LinearMap.comp_apply, hardShiftTransportLinear_apply]
  exact ⟨h.1.le.trans (hardShiftScreenProjection_norm_le _ _), h.2⟩

theorem hardShift_projectedTransport_entry_le (S Q P : Four) (hS : S ∈ futureCone)
    (hQ : Q ∈ futureCone) (hP : P ∈ futureCone) (n₀ n : Angle) (j : Fin 2) (a d : Axis)
    (hc : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0) (hp : (boostTo S (restLeg S n₀.val j)).2 ≠ 0) :
    |hardShiftProjectedTransport S Q P hS hQ hP n₀ n j (axis a) d| ≤ 1 := by
  have ha : ‖axis a‖ = 1 := by simp [axis, PiLp.norm_single]
  have h := (hardShift_projectedTransport_screen S Q P hS hQ hP n₀ n j (axis a) hc hp).1
  rw [ha] at h
  let w := hardShiftProjectedTransport S Q P hS hQ hP n₀ n j (axis a)
  have hw : |w d| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w d
  exact hw.trans h

end QG.Scalar.Scattering
