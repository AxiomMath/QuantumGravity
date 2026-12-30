import QG.Canonical.PathAccess
import QG.Scalar.Laboratory.Newton
import QG.Scalar.Laboratory.Paths.PathEnergy
import QG.Scalar.Laboratory.Paths.PathWitness
import QG.Scalar.Laboratory.Paths.PathLoads
import QG.Scalar.Laboratory.Resets.PathReset

/-! Assemble the native, reached gate trials with the all-layout geometric
identity and unconditional separable bound. The common reset grants
remain part of the native PathAccess limit. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Canonical

/-- The contrast has the prescribed negative sign at the small load and
uses the same measured Newton constant as the calibration. All resets
must still implement the physical gate limit under the common rule. -/
theorem pathExperiment_of_native_trials {c : Constants} {x : Realized c}
    {w : Field x} {rule : Admission.Rule x}
    (calibration : MeasuredG w (measuredNewton c))
    (tensor : signedTensor w)
    {b : ℝ} (hb : 0 < b)
    (expansion : ∀ l : Paths.Layout, big (𝓝[>] 0)
      (fun r => Paths.delta x l r + 7 * Real.pi * c.G * r^4 * Paths.cross l)
      (fun r => r^6))
    (trials : ∀ l : Paths.Layout, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Paths.SmallLoads x l r b ∧ Nonempty (Paths.Reset l r c) ∧
      ∀ R : Paths.Reset l r c, PathAccess.Limit rule w R) :
    PathAccess.Experiment rule w (measuredNewton c) := by
  refine ⟨calibration, tensor, b, hb, fun l => ?_⟩
  refine ⟨path_cross_eq_distanceCombination l, path_cross_pos l, expansion l, ?_⟩
  filter_upwards [trials l,
    path_delta_eventually_neg x l c.gravity (path_cross_pos l) (expansion l)] with r hr hneg
  exact ⟨hr.1, hneg, hr.2.1, hr.2.2, path_witness_noSeparableGain x l r _⟩

/-- The remaining path experiment inputs are the measured Newton laws
and the native signed-wait limits for every reset. The geometric expansion,
a common positive load budget and reset existence are supplied here. -/
theorem pathExperiment_of_calibration_and_limits {c : Constants} {x : Realized c}
    {w : Field x} {rule : Admission.Rule x}
    (calibration : MeasuredG w (measuredNewton c))
    (tensor : signedTensor w)
    (trials : ∀ l : Paths.Layout, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ R : Paths.Reset l r c, PathAccess.Limit rule w R) :
    PathAccess.Experiment rule w (measuredNewton c) := by
  apply pathExperiment_of_native_trials calibration tensor one_pos
    (path_delta_quartic_expansion x)
  intro l
  filter_upwards [eventually_smallLoads x l one_pos, self_mem_nhdsWithin, trials l] with
    r hLoad hPos hTrial
  exact ⟨hLoad, pathReset_nonempty c l (ne_of_gt hPos), hTrial⟩

end QG.Scalar.Laboratory
