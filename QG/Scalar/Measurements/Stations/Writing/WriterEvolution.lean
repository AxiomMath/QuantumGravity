import QG.Scalar.Measurements.Stations.Writing.StationEvolution

/-! Evolution of the literal writer program before the writer is assembled. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.ScalarModel.Stations (envelope)

set_option autoImplicit false

/-- The writer's cut self-adjointness supplies an actual unitary run from
zero to the end of its switch on the original apparatus. -/
theorem writerEvolution {c : Constants} {x : Realized c} (lab : Apparatus x)
    {n : ℕ} (V : Fin n → Op lab.H) (hV : ∀ j, IsSelfAdjoint (V j))
    {L σ : ℝ} {h : ℝ → ℝ} (hL : 0 < L) (hp : pulse h σ) :
    ∃ U : ℝ → Unitary lab.H lab.H,
      Evolved lab (envelope c L (2 * σ) σ h (∑ j, (1 + V j))) 0 (3 * L * σ) U ∧
      ∀ v, Continuous (fun t => U t v) := by
  have hσ := hp.1
  have hsum : IsSelfAdjoint (∑ j, (1 + V j)) :=
    isSelfAdjoint_sum _ fun j _ => (show IsSelfAdjoint (1 : Op lab.H) by simp).add (hV j)
  exact stationEvolution lab (by positivity)
    (stationEnvelope_smooth hp L (2 * σ) _).continuous.continuousOn
    (fun t _ => stationEnvelope_selfAdjoint hp L (2 * σ) hsum t)

end QG.Scalar.Measurements.Stations
