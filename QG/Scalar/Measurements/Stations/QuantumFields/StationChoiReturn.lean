import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiApprox
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiFactors
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiScaled
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiComplete
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiEntries
import QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra

/-! Strong limits on the generators suffice to recover the finite
channel on all matrix units of a fixed compression. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Laboratory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private interval_generated_idem from QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {H : Hilbert} {α r ι : Type} [Fintype r] [Fintype ι]

/-- The extra row from resolvent normalization vanishes on every test input.
Both the conditioning of the Gram operator and the number of terms of the
approximating polynomials are unrestricted. -/
theorem stationChoiReturn (l : Filter α) (Z : Set (Unitary H H))
    (N : α → Algebra H)
    (hZ : ∀ U ∈ Z, ∃ U' : α → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U' t) ∈ N t) ∧ ∀ v, Tendsto (fun t => U' t v) l (𝓝 (U v)))
    (u : ι → H.E) (p₀ : r) (B : Channel H (Register r))
    (hB : Accessible (generated (unitaryOp '' Z)) B.pull) :
    ∃ B' : ℕ × α → Channel H (Register r),
      (∀ᶠ t in stationChoiFilter l, Accessible (generated (N t.2)) (B' t).pull) ∧
      ∀ (i j : ι) (p q : r),
        Tendsto (fun t => ⟪u i, (B' t).pull (mu p q) (u j)⟫_ℂ)
          (stationChoiFilter l) (𝓝 ⟪u i, B.pull (mu p q) (u j)⟫_ℂ) := by
  obtain ⟨X, hX, hEntries, hOne⟩ := stationChoiFactors _ B hB
  rw [interval_generated_idem] at hX
  choose A hA hu hv using fun i p =>
    stationChoiApprox l Z N hZ (X i p) (hX i p) u (fun j => X i p (u j))
  let Y (t : ℕ × α) (i p : r) := A i p t
  let R (t : ℕ × α) := stationChoiScale (Y t)
  let W (t : ℕ × α) (i p : r) := Y t i p * R t
  choose B' hB' hAccess using fun t =>
    stationChoiComplete p₀ (W t) (1 - R t) (stationChoiScaled (Y t)).1
  have hGram : (stationChoiRows (fun i : r × r => X i.1 i.2)).adjoint.comp
      (stationChoiRows (fun i : r × r => X i.1 i.2)) = 1 := by
    rw [stationChoiRows_gram, Fintype.sum_prod_type]
    exact hOne
  have hLimit (j : ι) :
      (∀ i p, Tendsto (fun t => W t i p (u j)) (stationChoiFilter l) (𝓝 (X i p (u j)))) ∧
      Tendsto (fun t => (1 - R t) (u j)) (stationChoiFilter l) (𝓝 0) := by
    have h := stationChoiRows_tendsto (stationChoiFilter l)
      (fun t (i : r × r) => Y t i.1 i.2) (fun i => X i.1 i.2) (u j)
      (fun i => hu i.1 i.2 j) (fun i => hv i.1 i.2 j) hGram
    exact ⟨fun i p => h.1 (i, p), h.2⟩
  refine ⟨B', ?_, fun i j => stationChoiEntries _ p₀ B B' X W (fun t => 1 - R t)
    hEntries hB' (u i) (u j) (hLimit i).1 (hLimit j).1 (hLimit i).2 (hLimit j).2⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hA i)] with t ht
  obtain ⟨hW, hD⟩ := (stationChoiScaled (Y t)).2 (N t.2) ht
  exact hAccess t _ hW hD

end QG.Scalar.Measurements.Stations
