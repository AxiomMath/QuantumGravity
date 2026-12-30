import QG.Scalar.Laboratory.Resets.FiniteResetShift
import QG.Scalar.Laboratory.Resets.ResetWhiteSpan

/-! Strong limits of the projected cubic phases and exact conjugation on
the reset directions. The convergence premise is in the finite Gaussian laws. -/

noncomputable section

open Filter MeasureTheory Submodule
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition

variable {c : Constants} (A : Shear c) (b : WhiteBasis) (m : ℕ)

/-- The Gaussian tests for convergence of the projected cubic on the
consistent finite white cylinders. -/
structure ResetCubicConvergence : Prop where
  mem : ∀ n, MemLp (finiteResetCubic A b (n := n) m) 2 (gaussLaw 0)
  tail : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n (hn : N ≤ n),
    (∫ x, (finiteResetCubic A b (n := n) m x -
      finiteResetCubic A b (n := N) m (initial hn x)) ^ 2 ∂gaussLaw 0) < ε

variable {H : Hilbert} (S : Sectors H)

private def resetGaugeStep (t : ℝ) (n : ℕ) : Unitary H H :=
  S.cylinder b (finiteResetCubic_measurable A b (n := n) m) t

private theorem resetGaugeStep_cauchy (h : ResetCubicConvergence A b m)
    (t : ℝ) (u : realFrameSpace) :
    CauchySeq fun n => resetGaugeStep A b m S t n (S.M u S.vac) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := h.tail (ε ^ 2 / (t ^ 2 + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hp := (h.mem n).sub ((h.mem N).comp_measurePreserving (initial_preserving hn))
  have hi := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hb := S.cylinder_dist b (finiteResetCubic_measurable A b (n := n) m)
    ((finiteResetCubic_measurable A b (n := N) m).comp (initial_preserving hn).measurable) hi t
  have he := (lt_div_iff₀ (by positivity : 0 < t ^ 2 + 1)).mp (hN n hn)
  rw [mul_comm, add_mul, one_mul] at he
  unfold resetGaugeStep
  rw [S.cylinder_M, S.cylinder_M, LinearIsometryEquiv.dist_map,
    S.cylinder_initial b (finiteResetCubic_measurable A b (n := N) m) hn]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact hb.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) he)

private theorem resetGauge_exists (h : ResetCubicConvergence A b m) (t : ℝ) :
    ∃ V : Unitary H H, ∀ v, Tendsto (fun n => resetGaugeStep A b m S t n v) atTop (𝓝 (V v)) := by
  apply unitary_limit S.M_total _ (resetGaugeStep_cauchy A b m S h t)
  intro u
  simpa only [resetGaugeStep, S.cylinder_symm] using resetGaugeStep_cauchy A b m S h (-t) u

/-- The two signs of the phase act by unitary strong limits on the same field. -/
def resetGauge (h : ResetCubicConvergence A b m) (t : ℝ) : Unitary H H :=
  (resetGauge_exists A b m S h t).choose

theorem resetGauge_tendsto (h : ResetCubicConvergence A b m) (t : ℝ) (v : H.E) :
    Tendsto
      (fun n => S.cylinder b (finiteResetCubic_measurable A b (n := n) m) t v)
      atTop (𝓝 (resetGauge A b m S h t v)) :=
  (resetGauge_exists A b m S h t).choose_spec v

theorem resetGauge_inverse (h : ResetCubicConvergence A b m) (t : ℝ) :
    (resetGauge A b m S h t).symm = resetGauge A b m S h (-t) := by
  have hpos := resetGauge_tendsto A b m S h t
  have hneg := resetGauge_tendsto A b m S h (-t)
  apply LinearIsometryEquiv.ext
  intro v
  apply (LinearIsometryEquiv.symm_apply_eq _).mpr
  have hlim := unitary_tendsto_apply hpos (hneg v)
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun n => by
    rw [← S.cylinder_symm, LinearIsometryEquiv.apply_symm_apply])

/-- On every displacement whose white direction lies in the chosen finite
span, the completed phase conjugates the ordinary action to the physical
cut action. The same unitary works for the entire span. -/
theorem resetGauge_conjugation (h : ResetCubicConvergence A b m) {f : Amp}
    (hf : Amplitude f) (hs : shift f ∈ span ℝ (b '' Set.Iio m)) (v : H.E) :
    resetGauge A b m S h (-1 / c.hbar)
      (S.displacement f (resetGauge A b m S h (1 / c.hbar) v)) = A.W S b f v := by
  have hpos := resetGauge_tendsto A b m S h (1 / c.hbar) v
  have hdisp := ((S.displacement f).continuous.tendsto _).comp hpos
  have hl := unitary_tendsto_apply (resetGauge_tendsto A b m S h (-1 / c.hbar)) hdisp
  have hr := ((S.displacement f).continuous.tendsto _).comp
    ((A.form (shift f)).tendsto S b (-1 / c.hbar) v)
  apply tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨hfix, htail⟩ := resetWhiteSpan_project b hn hs
  exact (finiteResetCubic_conjugation A b S hf m htail hfix v).symm

end QG.Scalar.Laboratory
