import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution
import QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact
import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! Bounded station evolution on the full apparatus. -/

noncomputable section
open Set
open scoped NNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.ScalarModel.Stations (envelope)
open private free_continuous from QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverCompact

set_option autoImplicit false

/-- The exact strongly continuous unitary run on an ordered compact time interval. -/
theorem stationEvolution {c : Constants} {x : Realized c} (lab : Apparatus x)
    {V : ℝ → Op lab.H} {a b : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b)) (hself : ∀ t ∈ Icc a b, IsSelfAdjoint (V t)) :
    ∃ U : ℝ → Unitary lab.H lab.H, Evolved lab V a b U ∧
      ∀ v, Continuous (fun t => U t v) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  let bound : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  exact QG.Scalar.Binding.ReceiptBoundedEvolution.exists_evolved_of_strong lab
    (free_continuous lab) hab (B := bound)
    (fun t ht => (hB t ht).trans (le_max_left _ _))
    (fun v => hV.clm_apply continuousOn_const) hself

/-- The real pulse envelope preserves self-adjointness of the offset operator. -/
theorem stationEnvelope_selfAdjoint {c : Constants} {K : Hilbert} {h : ℝ → ℝ} {σ : ℝ}
    (hp : pulse h σ) (L s : ℝ) {G : Op K} (hG : IsSelfAdjoint G) (t : ℝ) :
    IsSelfAdjoint (envelope c L s σ h G t) := by
  rw [stationEnvelope_eq hp]
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all (c.hbar / L * h (t / L - s))) hG

end QG.Scalar.Measurements.Stations
