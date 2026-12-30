import QG.Scalar.Scattering.Collision.Generators.FullTruncatedCore
import QG.Scalar.Scattering.Collision.Generators.BoundedCollisionTaylor

/-! Pass the finite-degree Taylor expansion from occupation compressions to the full collision group. -/

noncomputable section
open Filter Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

/-- The truncated generator maps the collision core to itself. -/
def truncatedCoreStep (d : ℕ) : Module.End ℂ (collisionCoreSubmodule x) :=
  (h.truncatedCoreOperator hreserve d).toFun.codRestrict _ fun u => by
    obtain ⟨N, D, hD, hN⟩ := u.property
    exact ⟨N+(d+2), D, h.truncatedCoreOperator_energy hreserve d D u hD,
      h.truncatedCoreOperator_count hreserve d N u hN⟩

theorem truncatedCoreStep_energy (d : ℕ) (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) (k : ℕ) :
    boundedEnergy x D ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.truncatedCoreOperator_energy hreserve d D _ ih

theorem truncatedCoreStep_count (d n : ℕ) (u : collisionCoreSubmodule x)
    (hu : finiteCount x n u) (k : ℕ) :
    finiteCount x (n+k*(d+2)) ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E) := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.succ_mul, ← add_assoc]
    exact h.truncatedCoreOperator_count hreserve d _ _ ih

/-- Above the largest occupation reachable in (k) retained steps, the
compressed power equals the uncompressed core power. -/
theorem truncatedBandCompression_pow_eq_core (d : ℕ) (D : ℝ) (N n : ℕ)
    (u : collisionCoreSubmodule x) (hu : boundedEnergy x D u) (hn : finiteCount x n u)
    (k : ℕ) (hN : n+k*(d+2) ≤ N) :
    (h.truncatedBandCompression hreserve d D N ^ k) (u : x.H.E) =
      ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : n + k*(d+2) ≤ N := by rw [Nat.succ_mul] at hN; omega
    rw [pow_succ', mul_apply_eq_comp, ih hk, pow_succ', Module.End.mul_apply]
    have hN' : n+k*(d+2)+(d+2) ≤ N := by simpa only [Nat.succ_mul, add_assoc] using hN
    exact h.truncatedBandCompression_apply_eq_core hreserve d D N _ _
      (h.truncatedCoreStep_energy hreserve d D u hu k)
      (h.truncatedCoreStep_count hreserve d n u hn k) hN'

/-- The actual time-one evolution differs from the retained-degree Taylor
polynomial by the bounded degree tail and the next retained core power. -/
theorem fullCollision_truncated_taylor_remainder_le (d n : ℕ) {D : ℝ} {N : ℕ}
    (u : collisionCoreSubmodule x) (hD : 0 ≤ D) (hU : c.vertex * D ≤ 1)
    (hu : boundedEnergy x D u) (hn : finiteCount x N u) :
    ‖(show x.H.E from collision h.fullSignedRealization 1 (u : x.H.E)) -
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
        (Complex.I ^ k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E))‖ ≤
      (c.vertex * D)^((d : ℝ)+3/4) * (∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j) * ‖u‖ +
        ‖((h.truncatedCoreStep hreserve d ^ (n+1)) u : x.H.E)‖ / ((n+1).factorial : ℝ) := by
  let F (L : ℕ) := h.fullBandCompression D L
  let T (L : ℕ) := h.truncatedBandCompression hreserve d D L
  let P := ∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
    (Complex.I ^ k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E))
  let R := (c.vertex * D)^((d : ℝ)+3/4) * ∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j
  have ht : Tendsto (fun L => exp (Complex.I • F L) (u : x.H.E)) atTop
      (𝓝 (collision h.fullSignedRealization 1 (u : x.H.E))) := by
    simpa only [one_smul, F] using h.fullBandCompression_exp_tendsto_on_energy 1 hu
  refine le_of_tendsto ((ht.sub_const P).norm) ?_
  filter_upwards [eventually_ge_atTop (N+(n+1)*(d+2))] with L hL
  have hpow (k : ℕ) (hk : k ≤ n+1) : (T L ^ k) (u : x.H.E) =
      ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E) :=
    h.truncatedBandCompression_pow_eq_core hreserve d D L N u hu hn k
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) N).trans hL)
  have hP : (∑ k ∈ Finset.range (n+1), ((k.factorial : ℝ)⁻¹) •
      (Complex.I ^ k • (T L ^ k) (u : x.H.E))) = P := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hpow k (Finset.mem_range.mp hk).le]
  let B := F L - T L
  have hB : IsSelfAdjoint B :=
    (h.fullBandCompression_selfAdjoint D L).sub (h.truncatedBandCompression_selfAdjoint hreserve d D L)
  have hFB : T L + B = F L := by unfold B; abel
  have hpert := boundedCollision_exp_add_sub_le (T L) B
    (h.truncatedBandCompression_selfAdjoint hreserve d D L) hB (u : x.H.E)
  rw [hFB] at hpert
  have hTaylor := boundedCollision_taylor_remainder_le (T L)
    (h.truncatedBandCompression_selfAdjoint hreserve d D L) (u : x.H.E) n
  rw [hP, hpow (n+1) le_rfl] at hTaylor
  have hBbound : ‖B‖ ≤ R := h.truncatedBandCompression_error hreserve d hD hU L
  calc
    _ ≤ ‖exp (Complex.I • F L) (u : x.H.E) - exp (Complex.I • T L) (u : x.H.E)‖ +
      ‖exp (Complex.I • T L) (u : x.H.E) - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (hpert.trans (mul_le_mul_of_nonneg_right hBbound (norm_nonneg _))) hTaylor


end FullCollisionCoreBounds
end QG.Scalar.Scattering
