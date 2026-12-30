import QG.Scalar.Fields.Newton.Angular.HighRowAddition
import QG.Scalar.Fields.Newton.Angular.HighPriceSum

/-! Finite sums of the signed rows at a common interpolation scale. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- A fixed live list adds the row estimates with one copy of the uniform
price per row. The energy scale and the base point are common to all rows. -/
theorem high_row_sum {m : ℕ} {y : Amp} {R D : ℝ} {Z : Set E} (B : Finset ℕ)
    {V : ℕ → E → ℝ} (hPrice : ∀ i ∈ B, HighPhasePrice Z (V i))
    (hEstimate : ∀ i ∈ B, HighRowEstimate m y R D (newtonGradient (V i))) :
    HighRowEstimate m y R ((B.card : ℝ) * D) (newtonGradient (fun z => ∑ i ∈ B, V i z)) := by
  classical
  have hZero : newtonGradient (fun _ : E => (0 : ℝ)) = fun _ => 0 := by
    funext z
    simp only [newtonGradient, fderiv_const_apply, map_zero]
  induction B using Finset.induction_on with
  | empty =>
      simpa only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty, hZero] using
        HighRowEstimate.zero m y R
  | @insert i B hi ih =>
      have hMem : i ∈ insert i B := Finset.mem_insert_self i B
      have hRest j (hj : j ∈ B) := hPrice j (Finset.mem_insert_of_mem hj)
      have hRestEstimate j (hj : j ∈ B) := hEstimate j (Finset.mem_insert_of_mem hj)
      have hHead := hPrice i hMem
      have hTail := high_price_sum B hRest
      have hAdded := HighRowEstimate.add hHead.2.1 hTail.2.1
        (hEstimate i hMem) (ih hRest hRestEstimate)
      have hSplit : (fun z : E => ∑ j ∈ insert i B, V j z) =
          fun z => V i z + ∑ j ∈ B, V j z := by
        funext z
        exact Finset.sum_insert hi
      rw [hSplit, high_gradient_add hHead.1 hTail.1, Finset.card_insert_of_notMem hi,
        Nat.cast_succ, add_mul, one_mul]
      simpa only [add_comm D ((B.card : ℝ) * D)] using hAdded

end QG.Scalar.Fields
