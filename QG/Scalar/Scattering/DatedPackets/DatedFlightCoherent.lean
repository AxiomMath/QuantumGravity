import QG.Scalar.Scattering.DatedPackets.DatedFlightCrossing
import QG.Scalar.Scattering.DatedPackets.DatedFlightSlots

/-! Coherent coefficients of the vacuum-divided recursion at every
positive occupation. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

/-- The three terms are free creation, the two orders of the crossed
operation, and the ordered pair in the marked product. -/
theorem datedFlightStep_pair (A : Finset (Fin n)) (b d : Finset (Fin n) → H.E)
    {m : ℕ} (hm : m ≤ N) (h : realFrameSpace) :
    let P := fun k => orderedPower S k h
    let Λ := orderedOpening S T
    (((m+1 : ℕ) : ℂ)) * ⟪P (m+1), datedFlightStep S T N u r b d A⟫_ℂ =
      (∑ i ∈ A, ⟪P 1, u i⟫_ℂ * ⟪P m, b (A.erase i)⟫_ℂ) +
      ∑ i ∈ A, (Complex.I * ((if m = 0 then 0 else
        2 * ⟪P 2, T (r i)⟫_ℂ * ⟪P (m-1), d (A.erase i)⟫_ℂ) -
          ⟪orderedPure ((orderedInsert (r i)).adjoint (Λ (P 1))) (P m),
            orderedSplit S 1 m (d (A.erase i))⟫_ℂ) +
        ∑ l ∈ A.filter (· < i),
          -⟪Λ (P 1), orderedPure (r l) (r i)⟫_ℂ * ⟪P m, d ((A.erase i).erase l)⟫_ℂ) := by
  dsimp only
  have hne : ((m+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [datedFlightStep, map_sum, inner_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_add, inner_add_right, mul_add, orderedInsert_apply, smul_apply, map_smul,
    inner_smul_right, datedFlight_pure_pair S N m hm h, datedFlight_crossing_pair S T N m hm h,
    map_sum, inner_sum, mul_sum, mul_inv_cancel_left₀ hne, neg_apply, inner_neg_right,
    ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint]
  rw [mul_left_comm _ Complex.I, mul_inv_cancel_left₀ hne, add_assoc]

end QG.Scalar.Scattering
