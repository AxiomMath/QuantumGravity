import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneDiagonal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphRoots

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped InnerProductSpace ContDiff

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Point" => (Param × ℝ) × Space3
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)


def flightFrameInverseSpeed (H : DensityValues) : ℝ :=
  (flightFrameRoot H)^2 / (1 + H.lapseCorrection)

theorem flight_frame_inverse_speed (B : SeedBox e hχ b τ center) (θ : Param)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    let y := e.flow (energyData c (B.z θ)) t
    let r := fun z => flightFrameInverseSpeed (baseDensityValues c y (e.lift y) z)
    (∀ z, 0 < r z) ∧ (∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) z, r (U z) = r z) ∧
    ∀ z : Space3, z ≠ 0 → ∀ k : Space3,
      (ScalarModel.Stations.coneFrequency (B.D θ).g t z k +
        ScalarModel.Stations.coneFrequency (B.D θ).g t z (-k)) * r z = 2*‖k‖ := by
  intro y r
  let H (z : Space3) := baseDensityValues c y (e.lift y) z
  obtain ⟨hSpatial, hPos, hHalo⟩ := flight_frame_halo B θ ht
  have hMetric (z : Space3) : (H z).metric = (1 + (e.lift y).1.1 z) • (1 : Mat3) :=
    hSpatial z
  have hDiag (z : Space3) : (H z).metric 0 0 = 1 + (e.lift y).1.1 z := by
    rw [hMetric]
    simp
  have hLapse (z : Space3) : 1 + (H z).lapseCorrection = 1 + (e.lift y).2.1 z := rfl
  have hRoot (z : Space3) (hz : z ≠ 0) :
      flightFrameRoot (H z) = (B.A θ).ψ (t, ‖z‖) := by
    have hψ : 0 < (B.A θ).ψ (t, ‖z‖) := (flight_frame_plane_slice B θ ht hz).1
    rw [flightFrameRoot, hDiag, (hHalo z hz).1]
    rw [show (B.A θ).ψ (t, ‖z‖) ^ 4 = ((B.A θ).ψ (t, ‖z‖) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hψ.le]
  have hAt (z : Space3) (hz : z ≠ 0) :
      r z = (B.A θ).ψ (t, ‖z‖) ^ 2 / (B.A θ).lapse (t, ‖z‖) := by
    change flightFrameInverseSpeed (H z) = _
    rw [flightFrameInverseSpeed, hRoot z hz, hLapse, (hHalo z hz).2.1]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    change 0 < flightFrameInverseSpeed (H z)
    rw [flightFrameInverseSpeed, flightFrameRoot, hDiag, hLapse]
    exact div_pos (pow_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 (hPos z).1)) _) (hPos z).2
  · intro U z
    by_cases hz : z = 0
    · rw [hz, map_zero]
    · rw [hAt (U z) (fun h => hz (U.injective (h.trans (map_zero U).symm))), hAt z hz,
        U.norm_map]
  · intro z hz k
    obtain ⟨hψ, _, hCone⟩ := flight_frame_plane_slice B θ ht hz
    have hN : 0 < 1 + (H z).lapseCorrection := (hPos z).2
    have hOpp : (∑ i, (H z).shift i * (-k) i) = -(∑ i, (H z).shift i * k i) := by
      simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hCone k, hCone (-k), norm_neg, hOpp]
    change _ * flightFrameInverseSpeed (H z) = _
    rw [flightFrameInverseSpeed, hRoot z hz]
    field_simp [ne_of_gt hN, ne_of_gt hψ]
    ring

end QG.Scalar.Fields
