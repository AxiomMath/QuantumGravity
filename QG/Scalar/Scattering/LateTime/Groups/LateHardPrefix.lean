import QG.Scalar.Scattering.LateTime.Groups.LateHardQuartic
import QG.Scalar.Scattering.LateTime.Groups.LateHardMark
import QG.Scalar.Scattering.LateTime.Groups.LateLiftZero
import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard
import QG.Scalar.Scattering.LateTime.Groups.LateConservingSlot

/-! The bare and late conserving trial pairings have a common finite band prefix. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

/-- A single finite prefix contains every band on conserving hard pairs
at sufficiently small positive dilations. -/
theorem late_hard_prefix (A : CollisionData) (c : Constants) (d : ActiveBands.Data)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {U : Set (Shell r)} {V : Set (Shell s)}
    (h : Hard U V) :
    ∃ J : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ k ∈ U, ∀ l ∈ V, total k = total l →
      ∀ j ≥ J, ∀ i z, ActiveBands.block d A c j r s (a • k) (a • l) i z = 0 := by
  by_cases h22 : r = 2 ∧ s = 2
  · obtain ⟨rfl, rfl⟩ := h22
    obtain ⟨J, hJ⟩ := late_hard_quartic A c d h
    refine ⟨J, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact hJ a ha
  by_cases h23 : r = 2 ∧ s = 3
  · obtain ⟨rfl, rfl⟩ := h23
    refine ⟨1, ?_⟩
    filter_upwards [late_hard_mark A c h] with a ha k hk l hl he j hj i z
    cases j with
    | zero => omega
    | succ j =>
      rw [ActiveBands.block]
      split
      · exact ha k hk l hl he true (d.angular (j / 2)) i z
      · exact ha k hk l hl he false (d.angular (j / 2)) i z
  by_cases h32 : r = 3 ∧ s = 2
  · obtain ⟨rfl, rfl⟩ := h32
    refine ⟨1, ?_⟩
    filter_upwards [late_hard_mark A c (hard_swap h)] with a ha k hk l hl he j hj i z
    cases j with
    | zero => omega
    | succ j =>
      rw [ActiveBands.block]
      split
      · simp only [ActiveBands.originalLaw, ha l hl k hk he.symm true (d.angular (j / 2)) z i, map_zero]
      · simp only [ActiveBands.otherLaw, ha l hl k hk he.symm false (d.angular (j / 2)) z i, map_zero]
  refine ⟨1, Eventually.of_forall fun a k _ l _ _ j hj i z => ?_⟩
  cases j with
  | zero => omega
  | succ j =>
    rw [ActiveBands.block]
    split
    · unfold ActiveBands.originalLaw
      split <;> first | rfl | omega
    · unfold ActiveBands.otherLaw
      split <;> first | rfl | omega

/-- The bare and conserving principal tails vanish on supported trials
with a prefix independent of the date and the test packets. -/
theorem late_hard_tail {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) (d : ActiveBands.Data) (ϑ : Cutoff)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {U : Set (Shell r)} {V : Set (Shell s)}
    (hard : Hard U V) :
    ∃ J : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (u : Sector r) (v : Sector s),
      supported U u → supported V v → ∀ j ≥ J,
      let K := ActiveBands.block d A c j r s
      let f (K : KernelRS r s) := RadialForms.lifted x (RadialForms.entry p K) 0
        (p.trial a u) (p.trial a v)
      f K = 0 ∧ ∀ t, f (lateKernel c ϑ (ActiveBands.width d j) t K) = 0 := by
  obtain ⟨J, hJ⟩ := late_hard_prefix A c d hr hs (hard_permutedShellSet hard)
  refine ⟨J, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hJ] with a ha hband u v hu hv j hj
  intro K f
  have ha_pos : 0 < a := ha
  have hK (k : Shell r) (hk : k ∈ permutedShellSet U) (l : Shell s) (hl : l ∈ permutedShellSet V)
      (he : total k = total l) (i : Spins r) (z : Spins s) : K (a • k) (a • l) i z = 0 :=
    hband k hk l hl he j hj i z
  refine ⟨late_lift_zero_of_support p hr hs hard hu hv ha_pos K hK, fun t => ?_⟩
  refine late_lift_zero_of_support p hr hs hard hu hv ha_pos _ fun k hk l hl he i z => ?_
  simp only [lateKernel, hK k hk l hl he i z, mul_zero]

end QG.Scalar.Scattering
