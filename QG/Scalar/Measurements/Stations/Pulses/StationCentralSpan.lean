import QG.Scalar.Measurements.Stations.Pulses.StationCentralFrame
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

/-! The common canonical frame supplies the physical central generators
for any finite strongly differentiable family and its actual returned group. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.StationFlags QG.Canonical.Stations
open private L2Limit_target_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι]

/-- The zero-time amplitudes and their velocities have real coordinates
in the same finite canonical frame. -/
theorem stationCentralSpan_exists (G : ℝ → AxisIndex ι → Amp) (v : AxisIndex ι → Amp)
    (hG : ∀ j, Amplitude (G 0 j)) (hv : ∀ j, Amplitude (v j)) :
    ∃ (n : ℕ) (f : AxisIndex (Fin n) → Amp)
      (A D : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ),
      Shift (fun i => f (i,false)) (fun i => f (i,true)) ∧
      (∀ j, G 0 j =ᵐ[volume] ∑ i, A i j • f i) ∧
      (∀ j, v j =ᵐ[volume] ∑ i, D i j • f i) := by
  obtain ⟨n, f, a, hShift, h⟩ :=
    stationCentralFrame_exists (Sum.elim (G 0) v) (fun j => by cases j with | inl j => exact hG j | inr j => exact hv j)
  exact ⟨n, f, fun i j => a i (.inl j), fun i j => a i (.inr j),
    hShift, fun j => h (.inl j), fun j => h (.inr j)⟩

/-- Transfer the literal difference quotient to the canonical expansion
and construct the physical laboratory quadratures. -/
theorem stationCentral_of_limit {c : Constants} {x : Realized c}
    (w : Field x) (lab : Apparatus x) (G : ℝ → AxisIndex ι → Amp) (v : AxisIndex ι → Amp)
    (hG : ∀ j, Amplitude (G 0 j))
    (hDiff : ∀ j, L2Limit (𝓝[≠] (0 : ℝ))
      (fun s => s⁻¹ • (G s j - G 0 j)) (v j)) :
    Nonempty (Central (w := w) lab G) := by
  obtain ⟨_, f, A, D, hShift, hA, hD⟩ := stationCentralSpan_exists G v hG (fun j => (hDiff j).1)
  exact ⟨stationCentral w lab G f hShift A D hA
    (fun j => L2Limit_target_congr (hDiff j) (hD j))⟩

/-- Construct the central quadratures for the literal returned group
from the strong derivative at the selected date. -/
theorem stationReturnedGroupCentral_exists {c : Constants} {x : Realized c}
    {w : Field x} (lab : Apparatus x) (S : History → Tangent)
    (z : Label) {L : ℝ} (hL : 0 < L) (t : ℝ) (T : OscFrame w ι) (I : Finset ι)
    (v : AxisIndex {i // i ∈ I} → Amp)
    (hDiff : ∀ j, L2Limit (𝓝[≠] (0 : ℝ))
      (fun s => s⁻¹ • (returnedGroup w S z L t T I s j - returnedGroup w S z L t T I 0 j))
      (v j)) :
    Nonempty (Central (w := w) lab (returnedGroup w S z L t T I)) := by
  have hs := stationReturnedGroup_shift S z hL t T I
  refine stationCentral_of_limit w lab _ v ?_ hDiff
  rintro ⟨i, _|_⟩
  · exact (hs.1 i).1
  · exact (hs.1 i).2

end QG.Scalar.Measurements.Stations
