import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
import QG.Scalar.Scattering.Collision.Angular.PairHardTensor
import QG.Canonical.ActiveBands

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical

open private pairHard_angle_controls from QG.Scalar.Scattering.Collision.Angular.PairHardTensor

/-- The quartic block has a common finite angular range on conserving hard
supports, uniformly in the spin labels and positive dilations. -/
theorem late_hard_quartic (A : CollisionData) (c : Constants) (d : ActiveBands.Data)
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ J : ℕ, ∀ a : ℝ, 0 < a → ∀ p ∈ P, ∀ q ∈ Q, total p = total q →
      ∀ j ≥ J, ∀ i k, ActiveBands.block d A c j 2 2 (a • p) (a • q) i k = 0 := by
  obtain ⟨_, _, δ, _, _, hδ, _, hControl⟩ := scalar_hard_controls c h
  obtain ⟨_, L, _, _, hSupport⟩ := d.support
  have hDyad : Tendsto ActiveBands.dyad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hLDyad : Tendsto (fun k => L * ActiveBands.dyad k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDyad.const_mul L
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hLDyad.eventually_lt_const (show 0 < 4 * δ by positivity))
  refine ⟨2 * (m + 1) + 1, ?_⟩
  intro a ha p hp q hq hTotal j hj i k
  cases j with
  | zero => omega
  | succ n =>
    by_cases hParity : n % 2 = 0
    · obtain ⟨hFuture, _, hScalarAngle, hScalarGap⟩ :=
        hControl p hp q hq (by rw [signedLegs_sum_eq, hTotal, sub_self])
      have hGap := (pairHard_angle_controls hFuture hTotal.symm hScalarAngle hScalarGap i k).2
      let r := (1 - pairCos p q i k) / 2
      have hLower : 4 * δ ≤ ActiveBands.pairDistance (a • p) (a • q) i k := by
        calc
          4 * δ ≤ 4 * (r * (1 - r)) :=
            mul_le_mul_of_nonneg_left hGap (by norm_num)
          _ = ActiveBands.pairDistance (a • p) (a • q) i k := by
            unfold ActiveBands.pairDistance r
            rw [pairCos_hard_dilate hFuture hTotal.symm i k ha]
            ring
      have hAngular : d.angular (n / 2) (ActiveBands.pairDistance (a • p) (a • q) i k) = 0 := by
        by_contra hne
        have hUpper := (hSupport (n / 2) _ hne).2.resolve_left (by omega)
        exact (not_lt_of_ge (hLower.trans hUpper)) (hm (n / 2) (by omega))
      simp only [ActiveBands.block, hParity, ↓reduceIte, ActiveBands.originalLaw,
        hAngular, Complex.ofReal_zero, zero_mul]
    · rw [ActiveBands.block, ite_eq_right hParity]
      rfl

end QG.Scalar.Scattering
