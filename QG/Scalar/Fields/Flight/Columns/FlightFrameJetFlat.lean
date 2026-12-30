import QG.Scalar.Fields.Flight.Columns.FlightFrameJetEntry
import QG.Scalar.Fields.Flight.Columns.FlightFrameRateHessian

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

def flightFrameJetWeight : (Index) → ℕ
  | .inr (_,none) => 1
  | _ => 0

open private value_jet from QG.Scalar.Fields.Flight.Columns.FlightFrameJetEntry
open private hessianTerm hessian_sum from QG.Scalar.Fields.Flight.Corrections.FlightFrameHessianCoefficient

theorem flight_frame_jet_symmetry (c : Constants) {z : Space3 → Jet} {x : Space3}
    (h : 0 < (DensityValues.ofCoords (z x).1).metric.det) (i j : Index) :
    flightFrameJetEntry c z i j x = flightFrameJetEntry c z j i x := by
  exact ((flight_frame_lagrangian_smooth c h).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; simp)).eq _ _

theorem flight_frame_jet_flat (c : Constants) (i j : Index)
    (h : 0 < flightFrameJetWeight i + flightFrameJetWeight j) :
    flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0 = 0 := by
  have hRate (k : Index) (hk : 0 < flightFrameJetWeight k) :
      (flightFrameJetSlot c k).2 = 0 := by
    rcases k with k | ⟨k, _ | j⟩
    · simp [flightFrameJetWeight] at hk
    · rcases k with k | k
      · rw [flightFrameJetSlot, flight_frame_free_jet]
        funext r
        rcases r with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | k | k | ⟨i, j⟩ <;>
          simp [DensityRates.entry]
      · exact value_jet c k
    · simp [flightFrameJetWeight] at hk
  have hDet : 0 < (DensityValues.ofCoords flatValues.coords).metric.det := by
    change 0 < (1 : Mat3).det
    simp
  unfold flightFrameJetEntry
  rw [hessian_sum c _ _ (flatValues.coords, 0) hDet]
  have hPos : 0 < flightFrameJetWeight i ∨ 0 < flightFrameJetWeight j := by omega
  rcases hPos with hi | hj
  · simp [hessianTerm, hRate i hi]
  · simp [hessianTerm, hRate j hj]

end QG.Scalar.Fields
