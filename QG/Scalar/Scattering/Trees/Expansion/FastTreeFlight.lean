import QG.Scalar.Scattering.DatedPackets.DatedFlightCoherent
import QG.Scalar.Scattering.DatedPackets.DatedFlightCount
import QG.Scalar.Scattering.DatedPackets.DatedFlightInvariant
import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.Products.OrderedBlock

/-! The fixed-occupation vector formula for one step of the ordered flight. -/

noncomputable section

open Finset ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private datedFlight_count_ext datedFlight_power_count
  from QG.Scalar.Scattering.DatedPackets.DatedFlightCount
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin

private theorem fastTreeFlight_sector {H : Hilbert} (S : Sectors H) {j : ℕ} {u v : H.E}
    (hu : orderedCount S j u = u) (hv : orderedCount S j v = v)
    (h : ∀ a, ⟪orderedPower S j a, u⟫_ℂ = ⟪orderedPower S j a, v⟫_ℂ) :
    u = v := by
  simpa only [hu, hv] using datedFlight_count_ext S h

/-- The scaled positive occupation of one flight step is the sum of free
creation, both orders of crossing, and the chronological double mark. -/
theorem fastTreeFlight_step {H : Hilbert} {n : ℕ} (S : Sectors H)
    (T : Op H) (N : ℕ) (u r : Fin n → H.E)
    (U : Finset (Fin n)) (b d : Finset (Fin n) → H.E) {m : ℕ} (hm : m ≤ N) :
    let A := fun v : H.E => (orderedOpening S T).adjoint ∘L orderedInsert v
    let ins := fun (k : ℕ) (v z : H.E) =>
      (orderedSplit S 1 k).adjoint (orderedPure v z)
    (((m+1 : ℕ) : ℂ)) • orderedCount S (m+1) (datedFlightStep S T N u r b d U) =
      (∑ i ∈ U, ins m (u i) (b (U.erase i))) +
      ∑ i ∈ U, (Complex.I • ((if m = 0 then 0 else
        (2 : ℂ) • (orderedSplit S 2 (m-1)).adjoint (orderedPure (T (r i)) (d (U.erase i)))) -
          orderedBlock S 1 1 (A (r i)) m (d (U.erase i))) +
        ∑ l ∈ U.filter (· < i), -ins m (A (r l) (r i)) (d ((U.erase i).erase l))) := by
  intro A ins
  have hOne : m+1 = 1+m := Nat.add_comm m 1
  have hTwo (hm₀ : m ≠ 0) : m+1 = 2+(m-1) := by omega
  apply fastTreeFlight_sector S (j := m+1)
  · rw [map_smul, orderedCount_count, ite_eq_left rfl]
  · have hIns (v z : H.E) : orderedCount S (m+1) (ins m v z) = ins m v z := by
      rw [hOne]
      exact orderedSplit_adjoint_count S 1 m _
    have hOpen (v z : H.E) :
        orderedCount S (m+1)
          (if m = 0 then 0 else (2 : ℂ) • (orderedSplit S 2 (m-1)).adjoint (orderedPure v z)) =
        (if m = 0 then 0 else (2 : ℂ) • (orderedSplit S 2 (m-1)).adjoint (orderedPure v z)) := by
      by_cases hm₀ : m = 0
      · simp only [ite_eq_left hm₀, map_zero]
      · rw [ite_eq_right hm₀, map_smul, hTwo hm₀, orderedSplit_adjoint_count]
    have hBlock (B : Op H) (z : H.E) :
        orderedCount S (m+1) (orderedBlock S 1 1 B m z) = orderedBlock S 1 1 B m z := by
      rw [hOne, orderedBlock_output]
    simp only [map_add, map_sum, map_smul, map_sub, map_neg, hIns, hOpen, hBlock]
  · intro h
    have hIns (v z : H.E) :
        ⟪orderedPower S (m+1) h, ins m v z⟫_ℂ =
          ⟪orderedPower S 1 h, v⟫_ℂ * ⟪orderedPower S m h, z⟫_ℂ := by
      simp only [ins, adjoint_inner_right, hOne, orderedSplit_power, orderedPure_inner]
    have hOpen (v z : H.E) :
        ⟪orderedPower S (m+1) h,
          if m = 0 then 0 else (2 : ℂ) • (orderedSplit S 2 (m-1)).adjoint (orderedPure v z)⟫_ℂ =
          if m = 0 then 0 else (2 : ℂ) * ⟪orderedPower S 2 h, v⟫_ℂ *
            ⟪orderedPower S (m-1) h, z⟫_ℂ := by
      by_cases hm₀ : m = 0
      · simp only [ite_eq_left hm₀, inner_zero_right]
      · simp only [ite_eq_right hm₀, inner_smul_right, hTwo hm₀, adjoint_inner_right,
          orderedSplit_power, orderedPure_inner, mul_assoc]
    have hBlock (v z : H.E) :
        ⟪orderedPower S (m+1) h, orderedBlock S 1 1 (A v) m z⟫_ℂ =
          ⟪orderedPure ((orderedInsert v).adjoint ((orderedOpening S T) (orderedPower S 1 h)))
            (orderedPower S m h), orderedSplit S 1 m z⟫_ℂ := by
      simp only [orderedBlock, comp_apply, adjoint_inner_right, hOne, orderedSplit_power]
      rw [← adjoint_inner_left, orderedTensorMap_adjoint]
      simp only [adjoint_id, orderedTensorMap_pure, id_apply, A, adjoint_comp, adjoint_adjoint,
        comp_apply]
    have hDouble (v z : H.E) :
        ⟪orderedPower S 1 h, A v z⟫_ℂ =
          ⟪(orderedOpening S T) (orderedPower S 1 h), orderedPure v z⟫_ℂ := by
      simp only [A, comp_apply, adjoint_inner_right, orderedInsert_apply]
    rw [inner_smul_right, datedFlight_power_count, datedFlightStep_pair S T N u r U b d hm h]
    simp only [inner_add_right, inner_sum, inner_smul_right, inner_sub_right, inner_neg_right,
      hIns, hOpen, hBlock, hDouble, neg_mul]

end QG.Scalar.Scattering
