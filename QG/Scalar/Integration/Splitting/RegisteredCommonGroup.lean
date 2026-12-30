import QG.Scalar.Integration.Splitting.RegisteredCommonAction
import QG.Scalar.Integration.Splitting.RegisteredCountApproximation

/-! Common field action passes from finite count compressions to their groups. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open Scattering.FiniteCount (Action)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Common action of corresponding finite compressions passes to the two
unitary groups, on each family bounded in count and norm. -/
theorem count_common_action {c : Constants} {x : Realized c} (A D : FiniteCount.Action x.H)
    (hA : ∀ n v, v ∈ A.core n ↔ finiteCount x n v)
    (hD : ∀ n v, v ∈ D.core n ↔ finiteCount x n v)
    (out : Bool) (P : Submodule ℂ (ℝ → x.H.E))
    (hN : ∀ u ∈ P, ∃ n, ∀ t, finiteCount x n (u t))
    (hBound : ∀ u ∈ P, ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C)
    (hLocal : ∀ n, CommonAction out P (A.compression n) (D.compression n)) (s : ℝ) :
    CommonAction out P (unitaryOp (A.unitaryGroup s)) (unitaryOp (D.unitaryGroup s)) := by
  have hEvolve (N : ℕ) (r : ℝ) : CommonAction out P (A.evolve N r) (D.evolve N r) := by
    simp only [Action.evolve, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal]
    exact (((hLocal N).smul Complex.I).smul (r : ℂ)).exp hBound
  let R := min A.radius D.radius
  have hR : 0 < R := lt_min A.radius_pos D.radius_pos
  have hShort (r : ℝ) (hr : |r| ≤ R) :
      CommonAction out P (unitaryOp (A.unitaryGroup r)) (unitaryOp (D.unitaryGroup r)) := by
    have hApprox (u : ℝ → x.H.E) (hu : u ∈ P) (ε : ℝ) (hε : 0 < ε) :
        ∃ N : ℕ, (∀ t, ‖A.unitaryGroup r (u t) - A.evolve N r (u t)‖ ≤ ε) ∧
          (∀ t, ‖D.unitaryGroup r (u t) - D.evolve N r (u t)‖ ≤ ε) := by
      obtain ⟨n, hn⟩ := hN u hu
      obtain ⟨C, hC⟩ := hBound u hu
      have hCutA := count_approximation A hA u hn hC hε
      have hCutD := count_approximation D hD u hn hC hε
      exact ((hCutA.and hCutD).mono fun _ h =>
        ⟨h.1 r (hr.trans (min_le_left _ _)), h.2 r (hr.trans (min_le_right _ _))⟩).exists
    constructor
    · intro u hu
      apply fieldClose_approx
      intro ε hε
      obtain ⟨N, _, hNear⟩ := hApprox u hu ε hε
      exact ⟨fun t => D.evolve N r (u t), (hEvolve N r).1 u hu, Eventually.of_forall hNear⟩
    · intro u hu
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hThird : 0 < ε / 3 := by positivity
      obtain ⟨N, hNearA, hNearD⟩ := hApprox u hu (ε / 3) hThird
      filter_upwards [Metric.tendsto_nhds.mp ((hEvolve N r).2 u hu) (ε / 3) hThird] with t ht
      rw [dist_zero_right] at ht ⊢
      change ‖A.unitaryGroup r (u t) - D.unitaryGroup r (u t)‖ < ε
      have hTriangle := dist_triangle4 (A.unitaryGroup r (u t)) (A.evolve N r (u t))
        (D.evolve N r (u t)) (D.unitaryGroup r (u t))
      simp only [dist_eq_norm, norm_sub_rev (D.evolve N r (u t)) (D.unitaryGroup r (u t))]
        at hTriangle
      linarith only [hTriangle, hNearA t, hNearD t, ht]
  obtain ⟨m, hm⟩ := exists_nat_gt (|s| / R + 1)
  have hm₀ : 0 < (m : ℝ) := (by positivity : 0 < |s| / R + 1).trans hm
  let r := s / (m : ℝ)
  have hr : |r| ≤ R := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
    have h := (div_lt_iff₀ hR).mp (show |s| / R < (m : ℝ) by linarith only [hm])
    linarith only [h]
  have hStep := hShort r hr
  have hZero (X : Action x.H) : unitaryOp (X.unitaryGroup 0) = 1 :=
    ContinuousLinearMap.ext X.unitaryGroup_zero
  have hAdd (X : Action x.H) (p q : ℝ) :
      unitaryOp (X.unitaryGroup (p + q)) = unitaryOp (X.unitaryGroup p) * unitaryOp (X.unitaryGroup q) :=
    ContinuousLinearMap.ext fun v => (X.unitaryGroup_add p q v).symm
  have hIterate (k : ℕ) :
      CommonAction out P (unitaryOp (A.unitaryGroup ((k : ℝ) * r)))
        (unitaryOp (D.unitaryGroup ((k : ℝ) * r))) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_mul, hZero] using CommonAction.one out P
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hAdd A, hAdd D]
      exact ih.mul hStep
  have hTime : (m : ℝ) * r = s := by
    dsimp only [r]
    field_simp
  simpa only [hTime] using hIterate m


end QG.Scalar.Integration.RegisteredSplitting
