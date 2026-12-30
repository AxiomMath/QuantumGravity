import QG.Scalar.Scattering.DatedPackets.FieldJoin

/-! Finite products of bounded-count field inputs. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H) (r : ℕ) {n : ℕ} (v : Fin n → H.E)

private def fieldProductList : List (Fin n) → H.E
  | [] => S.vac
  | i :: L => fieldJoin S (r * L.length) r (orderedPure (fieldProductList L) (v i))

/-- Multiply the indicated inputs using a common particle-count bound per factor. -/
def fieldProduct (A : Finset (Fin n)) : H.E :=
  fieldProductList S r v (A.sort (· ≤ ·))

private theorem fieldProductList_low (L : List (Fin n)) :
    fieldProductList S r v L ∈ orderedLow S (r * L.length) := by
  cases L with
  | nil => simpa only [fieldProductList, List.length_nil, Nat.mul_zero] using orderedLow_vac S
  | cons i L =>
    rw [List.length_cons, Nat.mul_succ]
    exact fieldJoin_low S _ _ _

theorem fieldProduct_low (A : Finset (Fin n)) :
    fieldProduct S r v A ∈ orderedLow S (r * A.card) := by
  simpa only [fieldProduct, Finset.length_sort] using fieldProductList_low S r v (A.sort (· ≤ ·))

theorem fieldProduct_empty : fieldProduct S r v ∅ = S.vac := by
  rw [fieldProduct, Finset.sort_empty, fieldProductList]

private theorem fieldProductList_pair (hv : ∀ i, v i ∈ orderedLow S r) (h : realFrameSpace)
    (L : List (Fin n)) :
    ⟪S.expVec (configuration h), fieldProductList S r v L⟫_ℂ =
      (L.map (fun i => ⟪S.expVec (configuration h), v i⟫_ℂ)).prod := by
  induction L with
  | nil =>
    rw [fieldProductList, List.map_nil, List.prod_nil, Sectors.vac,
      S.coherent_pair (config_valid h) zero_amplitude]
    simp [pairAmp]
  | cons i L ih =>
    rw [fieldProductList, fieldJoin_pair S (fieldProductList_low S r v L) (hv i) h, ih,
      List.map_cons, List.prod_cons, mul_comm]

variable {v}

/-- Coherent testing computes the finite product without reference to its ordering. -/
theorem fieldProduct_pair (hv : ∀ i, v i ∈ orderedLow S r) (A : Finset (Fin n))
    (h : realFrameSpace) :
    ⟪S.expVec (configuration h), fieldProduct S r v A⟫_ℂ =
      ∏ i ∈ A, ⟪S.expVec (configuration h), v i⟫_ℂ := by
  rw [fieldProduct, fieldProductList_pair S r v hv h, ← List.prod_toFinset _
    (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- A fresh factor can be appended to the product at the previous cardinality bound. -/
theorem fieldProduct_insert (hv : ∀ i, v i ∈ orderedLow S r) {i : Fin n}
    {A : Finset (Fin n)} (hi : i ∉ A) :
    fieldProduct S r v (insert i A) =
      fieldJoin S (r * A.card) r (orderedPure (fieldProduct S r v A) (v i)) := by
  apply eqByTotal (config_total S)
  intro h
  rw [fieldProduct_pair S r hv (insert i A) h,
    fieldJoin_pair S (fieldProduct_low S r v A) (hv i) h,
    fieldProduct_pair S r hv A h, Finset.prod_insert hi, mul_comm]

end QG.Scalar.Scattering
