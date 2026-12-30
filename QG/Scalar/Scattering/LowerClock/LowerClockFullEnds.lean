import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
import QG.Scalar.Scattering.LowerClock.LowerClockFreeApproximation
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

/-! Both signed strong limits of the uncompressed represented angular series. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c}

open private lowerClock_free_tendsto_of_cutoff from QG.Scalar.Scattering.LowerClock.LowerClockFreeApproximation

private theorem lowerClock_free_error (R S : Op x.H) (t : ℝ) (u : x.H.E) :
    ‖delayFreeConjugate x R t u - delayFreeConjugate x S t u‖ ≤ ‖R-S‖ * ‖u‖ := by
  simp only [delayFreeConjugate_apply, ← map_sub (x.F.free (-t)), free_norm,
    ← sub_apply]
  exact ((R-S).le_opNorm _).trans_eq (by rw [free_norm])

/-- The finite-count bare operators have an operator-norm limit, and the
entire represented angular operator has both signed strong free limits
given by that same bare operator. -/
theorem lowerClock_gated_free_tendsto (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ G : LowerClockGatedOperator p A ϑ d B,
      ∃ Y : ℕ → ℕ → Op x.H, ∃ L : Op x.H,
        (∀ N, Summable (fun b => ‖Y N b‖)) ∧
        (∀ N b u v, ⟪v, Y N b u⟫_ℂ =
          ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s - 1),
            RadialForms.lifted x
              (RadialForms.entry p (ActiveBands.block d A c b (a-n) (s-n))) n
              (cut x B N u) (cut x B N v)) ∧
        Tendsto (fun N => ∑' b, Y N b) atTop (𝓝 L) ∧
        ∀ out u, Tendsto (fun t => delayFreeConjugate x G.op t u) (times out)
          (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • L u)) := by
  obtain ⟨E₁, hE₁, hFinite⟩ := lowerClock_cutBands_free_tendsto p A d hA hS hrows ϑ
  obtain ⟨E₂, hE₂, hTail⟩ := lowerClock_gatedCompression_tendsto p A d ϑ hA hS hrows
  refine ⟨min E₁ E₂, lt_min hE₁ hE₂, fun B hB G => ?_⟩
  let C (N : ℕ) := cut x B N * G.op * cut x B N
  have hC : Tendsto C atTop (𝓝 G.op) := hTail B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ G
  choose Y hY hEntry hSigned using hFinite B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ G
  let W (N : ℕ) := ∑' b, Y N b
  have hDiff (N M : ℕ) : ‖W N - W M‖ ≤ 2 * ‖C N - C M‖ := by
    apply (W N - W M).opNorm_le_bound (by positivity)
    intro u
    have hN := hSigned N true u
    have hM := hSigned M true u
    change Tendsto (fun t => delayFreeConjugate x (C N) t u) atTop (𝓝 ((-Complex.I/2) • W N u)) at hN
    change Tendsto (fun t => delayFreeConjugate x (C M) t u) atTop (𝓝 ((-Complex.I/2) • W M u)) at hM
    have h := le_of_tendsto' (hN.sub hM).norm (fun t => lowerClock_free_error (C N) (C M) t u)
    rw [← smul_sub, norm_smul, show ‖(-Complex.I/2 : ℂ)‖ = 1/2 by norm_num [norm_div]] at h
    change ‖W N u - W M u‖ ≤ _
    linarith
  obtain ⟨L, hL⟩ : ∃ L, Tendsto W atTop (𝓝 L) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC.cauchySeq (ε/2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hDiff m n).trans_lt (by have H := hN m hm n hn; rw [dist_eq_norm] at H; linarith)
  refine ⟨Y, L, hY, hEntry, hL, fun out u => ?_⟩
  let α : ℂ := if out then -Complex.I/2 else Complex.I/2
  let ev := ContinuousLinearMap.apply ℂ x.H.E u
  have hW : Tendsto (fun N => α • W N u) atTop (𝓝 (α • L u)) :=
    (ev.continuous.continuousAt.tendsto.comp hL).const_smul α
  have hb : Tendsto (fun N => ‖G.op - C N‖ * ‖u‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := G.op)).sub hC).norm.mul_const ‖u‖)
  exact lowerClock_free_tendsto_of_cutoff G.op C (fun N => α • W N u)
    (fun N => ‖G.op - C N‖ * ‖u‖) hb hW (fun N => hSigned N out u)
    (fun N t => lowerClock_free_error G.op (C N) t u)

/-- Identifying the bare entries on the finite-count core identifies the
two strong limits with the canonical gated graph action. -/
theorem lowerClock_hasFreeEnds_of_bareEntries (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (g : GeneratorLaw p A true) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      (∀ N (u v : collisionCoreSubmodule x), finiteCount x N u → finiteCount x N v →
        HasSum (fun b =>
          ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s - 1),
            RadialForms.lifted x
              (RadialForms.entry p (ActiveBands.block d A c b (a-n) (s-n))) n
              (cut x B N u) (cut x B N v))
          (liftElement p (prescribedBlock A c true) N (cut x B N u) (cut x B N v))) →
      ∀ G : LowerClockGatedOperator p A ϑ d B, G.HasFreeEnds := by
  obtain ⟨E, hE, hEnds⟩ := lowerClock_gated_free_tendsto p A d ϑ hA hS hrows
  refine ⟨E, hE, fun B hB hBare G out u y hGraph => ?_⟩
  obtain ⟨Y, L, hY, hEntry, hNorm, hFree⟩ := hEnds B hB G
  let P := LowerClock.gate x B
  have hP : P.adjoint = P := (LowerClock.gate_isSelfAdjoint x B).adjoint_eq
  have hIdentification : L u = P y := by
    apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
    intro v
    let M := max u.property.choose v.property.choose
    have hu : finiteCount x M u := finiteCount_mono (le_max_left _ _) u.property.choose_spec.choose_spec.2
    have hv : finiteCount x M v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
    let f := (innerSL ℂ (v : x.H.E)).comp (ContinuousLinearMap.apply ℂ x.H.E (u : x.H.E))
    have hlim := f.continuous.continuousAt.tendsto.comp hNorm
    change Tendsto (fun N => f (∑' b, Y N b)) atTop (𝓝 ⟪(v : x.H.E), L u⟫_ℂ) at hlim
    have hconst : Tendsto (fun N => f (∑' b, Y N b)) atTop (𝓝 ⟪(v : x.H.E), P y⟫_ℂ) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop M] with N hN
      have huN := finiteCount_mono hN hu
      have hvN := finiteCount_mono hN hv
      have h := hBare N u v huN hvN
      have hy := f.hasSum (hY N).of_norm.hasSum
      have hE (b : ℕ) : f (Y N b) = _ := hEntry N b u v
      simp_rw [hE] at hy
      rw [hy.unique h, LowerClock.cut_eq_gate_of_finiteCount x B huN,
        LowerClock.cut_eq_gate_of_finiteCount x B hvN]
      rw [← P.adjoint_inner_left, hP]
      exact (g.2.1 N B (P u) (P v) y (LowerClock.gate_boundedEnergy x B u)
        (LowerClock.gate_boundedEnergy x B v) (LowerClock.gate_finiteCount x B huN)
        (LowerClock.gate_finiteCount x B hvN) hGraph)
    exact tendsto_nhds_unique hlim hconst
  simpa only [hIdentification] using hFree out (u : x.H.E)

end QG.Scalar.Scattering
