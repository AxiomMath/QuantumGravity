import QG.Boson.Motion
import QG.Canonical.BlackHoles.TravelSplit

/-! Radial rearrangement of momentum space by countably many ordinary dilations. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel Function

namespace QG.Scalar.Binding

/-- A disjoint set of radial dilations from the full momentum space onto
a specified band. Pull back from each target piece at the indicated scale. -/
structure RadialTiles (ι : Type) (V : Set Space3) where
  source : ι → Set Space3
  target : ι → Set Space3
  scale : ι → ℝ
  positive : ∀ i, 0 < scale i
  measurable_source : ∀ i, MeasurableSet (source i)
  measurable_target : ∀ i, MeasurableSet (target i)
  radial : ∀ i (k l : Space3), ‖k‖ = ‖l‖ → (k ∈ target i ↔ l ∈ target i)
  pullback : ∀ i (k : Space3), k ∈ target i ↔ scale i • k ∈ source i
  disjoint_source : Pairwise (Disjoint on source)
  disjoint_target : Pairwise (Disjoint on target)
  covers : ∀ᵐ k ∂volume, ∃ i, k ∈ source i
  image : ∀ᵐ k ∂volume, k ∈ V ↔ ∃ i, k ∈ target i

end QG.Scalar.Binding
