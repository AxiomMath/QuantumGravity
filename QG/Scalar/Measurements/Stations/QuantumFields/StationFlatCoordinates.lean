import QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinatesDomain
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMoments

/-! Finite moment coordinates for the vacuum radial inverse. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Records (degreeLines mem_degreeLines)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private degreeLines_card_le from QG.Scalar.Measurements.Area.Synthesis.SlotFamilyGeometry
open private stationFlatMoments_lowerAll_factor from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMoments

set_option autoImplicit false

private theorem stationFlatModeData {B : ℝ} (F : stationFlatDomain B) (j : ModeIndex) :
    ContDiff ℝ ∞ (F.val j) ∧ HasCompactSupport (F.val j) ∧
      ∀ r ∉ Ioo 0 B, F.val j r = 0 := by
  have hF := (stationFlatDomain_mem_iff.mp F.property).1
  obtain ⟨K, hK, hKU, hFK⟩ := hF.1
  refine ⟨contDiff_infty.mpr (hF.2.1 j),
    hK.of_isClosed_subset (isClosed_tsupport _) (hFK j), fun r hr => ?_⟩
  exact Function.notMem_support.mp fun h => hr (hKU (hFK j (subset_tsupport _ h)))

private theorem stationFlatRawMoment_integrable {B : ℝ} (F : stationFlatDomain B)
    (j : ModeIndex) (n : ℕ) : Integrable (fun r : ℝ => F.val j r * r^n) := by
  obtain ⟨hs, hc, _⟩ := stationFlatModeData F j
  exact (hs.continuous.mul (continuous_id.pow n)).integrable_of_hasCompactSupport
    (hc.mul_right)

private def stationFlatRawMoment (B : ℝ) (j : ModeIndex) (n : ℕ) :
    stationFlatDomain B →ₗ[ℝ] ℝ where
  toFun F := ∫ r : ℝ, F.val j r * r^n
  map_add' F G := by
    change (∫ r : ℝ, (F.val j r + G.val j r) * r^n) = _
    simp_rw [add_mul]
    exact integral_add (stationFlatRawMoment_integrable F j n)
      (stationFlatRawMoment_integrable G j n)
  map_smul' a F := by
    change (∫ r : ℝ, (a * F.val j r) * r^n) = a * ∫ r : ℝ, F.val j r * r^n
    simp_rw [mul_assoc, integral_const_mul]

private def stationFlatMomentFactor (j : ModeIndex) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j.degree, (1 - 2*((k+1 : ℕ) : ℝ)/(((k+1 : ℕ) : ℝ)+(n : ℝ)+1))

private theorem stationFlatLoweredMoment {B : ℝ} (hB : 0 < B)
    (F : stationFlatDomain B) (j : ModeIndex) (n : ℕ) :
    (∫ r : ℝ, lowerAll j.degree (F.val j) r * r^n) =
      stationFlatMomentFactor j n * stationFlatRawMoment B j n F := by
  obtain ⟨hs, hc, hvanish⟩ := stationFlatModeData F j
  exact stationFlatMoments_lowerAll_factor j.degree n (gramData_of_smooth_compact hs hc) hB.le
    (fun r hr => hvanish r fun h => not_lt_of_ge hr h.1)
    (fun r hr => hvanish r fun h => not_lt_of_ge hr.le h.2)

/-- A real-linear list of the requested lowered moments has at most `6*N^3`
coordinates. All other degrees vanish by the radial Cayley cancellation. -/
theorem stationFlatCoordinates {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N) :
    ∃ (ι : Type) (_ : Fintype ι) (M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ)),
      Fintype.card ι ≤ 36*N^3 ∧ ∀ F, M F = 0 → ∀ (j : ModeIndex) (n : ℕ), n < N →
        (∫ r : ℝ, lowerAll j.degree (F.val j) r * r^n) = 0 := by
  let ι := ↥(degreeLines (N-1)) × Fin N
  let M : stationFlatDomain B →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun p : ι =>
      stationFlatMomentFactor p.1.val p.2.val • stationFlatRawMoment B p.1.val p.2.val
  refine ⟨ι, inferInstance, M, ?_, ?_⟩
  · change Fintype.card (↥(degreeLines (N-1)) × Fin N) ≤ 36*N^3
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    calc
      _ ≤ (3 * ((N-1) + 1) * (2 * (N-1) + 1)) * N :=
        Nat.mul_le_mul_right _ (degreeLines_card_le (N-1))
      _ ≤ (3 * N * (2*N)) * N := by
        rw [show N-1+1 = N by omega]
        exact Nat.mul_le_mul_right N (Nat.mul_le_mul_left (3*N) (by omega))
      _ ≤ _ := by
        calc
          (3 * N * (2*N)) * N = 6 * N^3 := by ring
          _ ≤ 36 * N^3 := Nat.mul_le_mul_right _ (by decide)
  · intro F hF j n hn
    by_cases hj : j.degree < N
    · let p : ι := ⟨⟨j, (mem_degreeLines _ _).mpr (by omega)⟩, ⟨n, hn⟩⟩
      have hp := congrFun hF p
      exact (stationFlatLoweredMoment hB F j n).trans hp
    · obtain ⟨hs, hc, hvanish⟩ := stationFlatModeData F j
      exact stationFlatMoments_lowerAll j.degree n (by omega) (gramData_of_smooth_compact hs hc) hB
        (fun r hr => hvanish r fun h => not_lt_of_ge hr h.1)
        (fun r hr => hvanish r fun h => not_lt_of_ge hr.le h.2)

end QG.Scalar.Measurements.Stations
