import QG.Scalar.Measurements.Stations.Pulses.StationPulseRow
import QG.Scalar.Measurements.Stations.Writing.StationCopyBattery

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison
open private pullOp_adjoint from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

/-- A waited returned cut stays a strongly continuous self-adjoint contraction after adjoining the idle. -/
theorem stationAppliedCut {ι : Type} {lab : Apparatus x} {T : OscFrame w ι}
    {p : Finset ι} {g : ℝ → AxisIndex ↥p → Amp} {H Y : Hilbert}
    (J : Split lab.H H Y) (S : ∀ s, Return lab T p (fun _ => g s))
    (O : Op lab.H) (L a t σ : ℝ) (ho : IsSelfAdjoint O) (hn : ‖O‖ ≤ 1)
    (hc : ∀ v, ContinuousOn (fun s => pullOp (S s).identify O v) (Icc (-σ) σ)) :
    let B := fun s => stationWaitedCut J (S s) O L a (t+s)
    (∀ s, (B s).adjoint = B s ∧ ‖B s‖ ≤ 1) ∧
    ∀ v, ContinuousOn (fun s => B s v) (Icc (-σ) σ) := by
  intro B
  let A (s : ℝ) := pullOp (S s).identify O
  let W (s : ℝ) := stationCopyBattery lab L a (t+s)
  let C (s : ℝ) := pullOp (W s) (A s)
  have hA (s : ℝ) : ‖A s‖ ≤ 1 := (stationPullNorm (S s).identify O).trans hn
  have hC (s : ℝ) : ‖C s‖ ≤ 1 := (stationPullNorm (W s) (A s)).trans (hA s)
  have hAdj (s : ℝ) : (C s).adjoint = C s := by
    change (pullOp (W s) (pullOp (S s).identify O)).adjoint = _
    rw [pullOp_adjoint, pullOp_adjoint, ho.adjoint_eq]
  have hStrong (v : lab.H.E) : ContinuousOn (fun s => C s v) (Icc (-σ) σ) := by
    intro s hs
    have hW (u : lab.H.E) : Tendsto (fun r => W r u) (𝓝[Icc (-σ) σ] s) (𝓝 (W s u)) := by
      have hw : Continuous (fun r => W r u) :=
        (stationCopyBattery_continuous lab L a u).comp (continuous_const.add continuous_id)
      exact hw.continuousAt.continuousWithinAt.tendsto
    have hReached : Tendsto (fun r => A r (W r v)) (𝓝[Icc (-σ) σ] s) (𝓝 (A s (W s v))) :=
      Scattering.tendsto_apply_of_uniform_bound hA (hW v) ((hc (W s v)) s hs).tendsto
    exact QG.Boson.unitary_tendsto_apply (tendsto_unitary_symm_apply hW) hReached
  refine ⟨fun s => ⟨?_, (pullNorm J.left.toOperation (C s)).trans (hC s)⟩, ?_⟩
  · change (J.left.pull (C s)).adjoint = J.left.pull (C s)
    rw [← pullAdjoint J.left.toOperation, hAdj]
  · intro v s hs
    exact splitLeft_strong J hC (fun u => (hStrong u s hs).tendsto) v

end QG.Scalar.Measurements.Stations
