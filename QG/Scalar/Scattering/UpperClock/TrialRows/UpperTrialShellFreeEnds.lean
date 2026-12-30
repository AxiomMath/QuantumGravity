import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramDyads
import Mathlib.Analysis.Normed.Group.Tannery

/-! Free decay of the full interaction on the original free energy
graph, with a square-summable majorant independent of the signed time. -/

noncomputable section
open Filter Set MeasureTheory QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame

private theorem trialFreeEnergyGraph {c : Constants} (x : Realized c) (t : ℝ)
    {v w : x.H.E} (h : Graph x.F.energy.operator v w) :
    Graph x.F.energy.operator (x.F.free t v) (x.F.free t w) := by
  have ht := ((x.F.free t).continuous.tendsto w).comp
    ((graphCuts x.F.energy freqMeas v w).mp h)
  apply (graphCuts x.F.energy freqMeas _ _).mpr
  apply ht.congr
  intro n
  change x.F.energy.bounded (forward c.hbar t) (x.F.energy.bounded (cut freq n) v) =
    x.F.energy.bounded (cut freq n) (x.F.energy.bounded (forward c.hbar t) v)
  rw [boundedMul x.F.energy (forwardBB c.hbar t) (cutBB freqMeas n),
    boundedMul x.F.energy (cutBB freqMeas n) (forwardBB c.hbar t), mul_comm]

/-- If every measured shell row decays at the two free ends, the actual
infinite shell interaction decays on every original free-graph vector.
The majorant uses only the original (L^2) free-energy norm. -/
theorem TrialShellBounds.interaction_freeEnds {c : Constants} (x : Realized c)
    {C : ℕ → Op x.H} {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    (hDecay : ∀ i, decaysOnFree x (C i)) (out : Bool)
    {v w : x.H.E} (h : Graph x.F.energy.operator v w) :
    Tendsto (fun t => ∑' i, C i (x.F.free t v)) (times out) (𝓝 0) := by
  let P (i : ℕ) := x.F.energy.P (trialShell a i)
  let f (t : ℝ) (i : ℕ) := C i (x.F.free t v)
  let b (i : ℕ) := ((ζ/3) * ‖P i w‖)^2
  have hB : Summable b := by
    apply summable_of_sum_le (fun i => sq_nonneg _)
    intro I
    change ∑ i ∈ I, ((ζ/3)*‖P i w‖)^2 ≤ (ζ/3)^2 * (3*‖w‖^2)
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_trialShell_projection_sq x.F.energy D.scale_pos I w)
      (sq_nonneg _)
  have hP (t : ℝ) (i : ℕ) : P i (x.F.free t w) = x.F.free t (P i w) := by
    have hp : MeasurableSet (trialShell a i) := measurableSet_Icc
    change x.F.energy.P (trialShell a i) (x.F.energy.bounded (forward c.hbar t) w) =
      x.F.energy.bounded (forward c.hbar t) (x.F.energy.P (trialShell a i) w)
    rw [← boundedInd _ hp, boundedMul _ (indBB hp) (forwardBB c.hbar t),
      boundedMul _ (forwardBB c.hbar t) (indBB hp), mul_comm]
  have hcol (t : ℝ) (i : ℕ) : ‖f t i‖ ≤ (ζ/3)*‖P i w‖ := by
    have he := DFunLike.congr_fun (D.support i).2 (x.F.free t v)
    change C i (P i (x.F.free t v)) = f t i at he
    rw [← he]
    have hl := trialShell_projection_le D.scale_pos x.F.energy (trialFreeEnergyGraph x t h) i
    change ‖P i (x.F.free t v)‖ ≤ _ at hl
    rw [show x.F.energy.P (trialShell a i) = P i from rfl, hP t i, free_norm] at hl
    refine ((C i).le_opNorm _).trans ((mul_le_mul (D.price i) hl (norm_nonneg _) (by
      have := D.price_nonneg
      have := D.scale_pos
      positivity)).trans_eq ?_)
    have hn : a*(2 : ℝ)^i ≠ 0 := by have := D.scale_pos; positivity
    field_simp [ne_of_gt D.scale_pos]
    ring
  have hbound (t : ℝ) (i : ℕ) : ‖f t i‖^2 ≤ b i :=
    pow_le_pow_left₀ (norm_nonneg _) (hcol t i) 2
  have hLim : Tendsto (fun t => ∑' i, ‖f t i‖^2) (times out) (𝓝 0) := by
    simpa only [tsum_zero] using (tendsto_tsum_of_dominated_convergence hB
      (f := fun t i => ‖f t i‖^2) (g := fun _ => (0 : ℝ))
      (fun i => by simpa only [ScalarModel.times, f, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hDecay i out v).norm.pow 2))
      (Eventually.of_forall fun t i => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound t i))
  have hsq (t : ℝ) : ‖∑' i, f t i‖^2 ≤ 3 * ∑' i, ‖f t i‖^2 := by
    have hOut (i : ℕ) : P i (f t i) = f t i :=
      DFunLike.congr_fun (D.support i).1 (x.F.free t v)
    have hEval : Summable (fun i => ‖f t i‖^2) :=
      hB.of_nonneg_of_le (fun i => sq_nonneg _) (hbound t)
    have hSum := summable_trialShell_output x.F.energy D.scale_pos (f t) hOut hEval
    exact le_of_tendsto_of_tendsto (hSum.hasSum.norm.pow 2)
      (tendsto_const_nhds.mul hEval.hasSum)
      (Eventually.of_forall fun I => norm_sq_sum_trialShell_output x.F.energy D.scale_pos (f t) hOut I)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hThree : Tendsto (fun t => 3 * ∑' i, ‖f t i‖^2) (times out) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hLim
  filter_upwards [(tendsto_order.1 hThree).2 (ε^2) (sq_pos_of_pos hε)] with t ht
  rw [dist_zero_right]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hsq t).trans_lt ht)

end QG.Scalar.Scattering
