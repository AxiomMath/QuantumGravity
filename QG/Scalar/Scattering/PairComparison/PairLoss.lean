import QG.Scalar.Scattering.PairComparison.PairComparisonData
import QG.Scalar.Scattering.PairComparison.PairGraphSmall
import QG.Scalar.Scattering.PairComparison.PairLossAssembly
import QG.Scalar.Scattering.Trees.Vertices.Shape
import QG.Scalar.Scattering.SoftLimits.Packets.Singleton

/-! The uniform stationary pair loss applied to a neighborhood of the recoil shape. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- The auxiliary comparison spectrum satisfies the uniform stationary
three-graviton probability bound on every two-scalar energy ball. -/
theorem pairComparison_uniformLoss {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio) :
    UniformPairLoss (pairComparisonPackets p A hA) := by
  have hg := pairComparisonRealization_generator p A hA
  exact uniformPairLoss_of_small_graph_bound hg (exists_pairGenerator_small_graph_bound hg hA)

theorem local_pair_loss {c : Constants} {y : Realized c} (q : Packets y)
    (h : UniformPairLoss q) :
    ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v, aroundFive d (199 / 10000) δ u v →
      ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
        tripleMass q a u ≤ B * a ^ 8 * (1 + |Real.log a|) ^ b := by
  intro d hd
  let η : ℝ := 199 / 10000
  let p := fiveIn d η
  let D := 2 * d + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcenter := (fiveIn_shell d η hd).1
  have hlegs : ∀ᶠ k in 𝓝 p, ∀ i : Fin 2, k i ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    have ho : IsOpen {k : Shell 2 | k i ≠ 0} :=
      (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl
    exact ho.mem_nhds (hcenter i)
  have henergy : ∀ᶠ k in 𝓝 p, (total k).1 < D := by
    have hc : Continuous (fun k : Shell 2 => (total k).1) := by
      unfold total nullVec
      fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    change (total (fiveIn d η)).1 < 2 * d + 1
    rw [fiveIn_total d η hd]
    linarith
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp (hlegs.and henergy)
  let δ := ε / 2
  let P := Metric.closedBall p δ
  have hδ : 0 < δ := half_pos hε
  have hP : IsCompact P := isCompact_closedBall _ _
  have hlocal (k : Shell 2) (hk : k ∈ P) : (∀ i, k i ≠ 0) ∧ (total k).1 < D :=
    hnear ((Metric.mem_closedBall.mp hk).trans_lt (half_lt_self_iff.mpr hε))
  obtain ⟨b, h⟩ := h
  obtain ⟨C, _, hC⟩ := h D hD
  refine ⟨δ, hδ, ?_⟩
  intro u v hp
  have hu : supported P u := hp.1
  have hcu : ∀ i (m : ℕ), ContDiff ℝ m (fun k => u k i) := hp.2.2.1
  obtain ⟨U, _, hU, _⟩ := hp.2.2.2.2
  have hSmooth := smooth_singleton c hP (fun k hk => (hlocal k hk).1) hu hcu
  have hball : scalarBall c D u := by
    refine ⟨(hSmooth.1 u (Set.mem_singleton u)).2.1, ?_⟩
    filter_upwards [hu.2] with k hk i hi
    have hkP : k ∈ P := by
      by_contra hkP
      exact hi (congrFun (hk hkP) i)
    refine ⟨?_, (hlocal k hkP).2.le⟩
    by_contra hn
    exact hi (by rw [hU k i, ite_eq_right hn])
  refine ⟨C * ‖q.inject 2 u‖ ^ 2, b, ?_⟩
  filter_upwards [hC] with a ha
  calc
    tripleMass q a u ≤ C * a ^ 8 * (1 + |Real.log a|) ^ b * ‖q.inject 2 u‖ ^ 2 := ha u hball
    _ = C * ‖q.inject 2 u‖ ^ 2 * a ^ 8 * (1 + |Real.log a|) ^ b := by ring

end QG.Scalar.Scattering
