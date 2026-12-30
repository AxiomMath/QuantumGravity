import QG.Scalar.Scattering.DatedPackets.DatedFlightParity
import QG.Scalar.Scattering.Products.FieldCreate

/-! The exact occupation and the first-leg contraction of the free coefficient. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields

open private config_total from QG.Boson.Removal.Extension
open private datedFlight_count_ext from QG.Scalar.Scattering.DatedPackets.DatedFlightCount
open private fieldCreate_lower_single fieldCreate_vac_orthogonal
  from QG.Scalar.Scattering.Products.FieldCreate
open private crossingAppend crossingAppend_apply from QG.Scalar.Scattering.Products.OrderedCrossing

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

/-- The free coefficient lies in the exact occupation of its input cardinality. -/
theorem datedFlight_free_count (A : Finset (Fin n)) :
    orderedCount S A.card (datedFlightWeight S T N u r A 0) =
      datedFlightWeight S T N u r A 0 := by
  let W := datedFlightWeight S T N u r A 0
  have hsum : HasSum (fun m => orderedCount S m W) (orderedCount S A.card W) := by
    refine hasSum_single A.card fun m hm => ?_
    by_contra hne
    obtain ⟨_, hupper, hlower, _⟩ := datedFlightWeight_count S T N u r A 0 m hne
    exact hm (by omega)
  exact hsum.unique (wickVertexDyadic_numberSector_sum S W)

private theorem datedFlight_free_product (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hN : A.card ≤ N) :
    datedFlightWeight S T N u r A 0 = fieldProduct S 1 u A := by
  have hlow (i : Fin n) : u i ∈ orderedLow S 1 := orderedLow_of_count S le_rfl (hu i)
  apply eqByTotal (config_total S)
  intro a
  rw [datedFlightWeight_free S T N u r A hN a, fieldProduct_pair S 1 hlow A a]
  apply prod_congr rfl
  intro i _
  rw [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, hu i]

private theorem datedFlight_free_join_vac {k : ℕ} {b : H.E} (hb : b ∈ orderedLow S k)
    (c : ℂ) : fieldJoin S 1 k (orderedPure (c • S.vac) b) = c • b := by
  rw [← crossingAppend_apply, map_smul, crossingAppend_apply, map_smul,
    fieldJoin_eq_of_low S (orderedLow_mono S (Nat.zero_le 1) (orderedLow_vac S))
      hb (orderedLow_vac S) hb, fieldJoin_vac_left S hb]

private theorem datedFlight_free_split_power (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hN : A.card ≤ N) {j : ℕ} (hj : A.card = j+1)
    (h a : realFrameSpace) :
    ⟪orderedPure (orderedPower S 1 a) (orderedPower S j h),
      orderedSplit S 1 j (datedFlightWeight S T N u r A 0)⟫_ℂ =
      ∑ i ∈ A, ⟪orderedPower S 1 a, u i⟫_ℂ *
        ∏ l ∈ A.erase i, ⟪orderedPower S 1 h, u l⟫_ℂ := by
  let W := datedFlightWeight S T N u r A 0
  have hcount : orderedCount S (j+1) W = W := by
    simpa only [hj, W] using datedFlight_free_count S T N u r A
  have hlow (i : Fin n) : u i ∈ orderedLow S 1 := orderedLow_of_count S le_rfl (hu i)
  have hvac (i : Fin n) : ⟪S.vac, u i⟫_ℂ = 0 :=
    fieldCreate_vac_orthogonal S (by decide : 1 ≠ 0) (hu i)
  have hlower := orderedLower_count S (show j ≤ N by omega) a W
  rw [hcount] at hlower
  change ⟪orderedPure (orderedPower S 1 a) (orderedPower S j h), orderedSplit S 1 j W⟫_ℂ = _
  rw [← orderedInsert_apply, ← ContinuousLinearMap.adjoint_inner_right, ← hlower,
    show W = fieldProduct S 1 u A from datedFlight_free_product S T N u r hu A hN,
    fieldProduct_lower S a hlow A (by simpa only [one_mul] using hN), inner_sum]
  apply sum_congr rfl
  intro i hi
  have hcard : j = (A.erase i).card := by
    have := card_erase_add_one hi
    omega
  have herase : fieldProduct S 1 u (A.erase i) ∈ orderedLow S (A.erase i).card := by
    simpa only [one_mul] using fieldProduct_low S 1 u (A.erase i)
  rw [one_mul, fieldCreate_lower_single S N a (hu i),
    datedFlight_free_join_vac S herase, inner_smul_right,
    fieldProduct_leading S 1 hlow hvac (A.erase i) j hcard.le h, ite_eq_left hcard]

private theorem datedFlight_split_pair_count (j : ℕ) (h : realFrameSpace) (y w : H.E) :
    ⟪orderedPure (orderedCount S 1 y) (orderedPower S j h), orderedSplit S 1 j w⟫_ℂ =
      ⟪orderedPure y (orderedPower S j h), orderedSplit S 1 j w⟫_ℂ := by
  let L (z : H.E) := (innerSL ℂ (orderedPure z (orderedPower S j h))).comp (orderedSplit S 1 j)
  have hL : L (orderedCount S 1 y) = L y := by
    apply onTotal (config_total S)
    intro a
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, orderedSplit_exp,
      orderedPure_inner, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
      orderedCount_power]
  exact DFunLike.congr_fun hL w

/-- Testing the first leg of the free split contracts one input at a time. -/
theorem datedFlight_free_split (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hN : A.card ≤ N) {j : ℕ} (hj : A.card = j+1)
    (h : realFrameSpace) (y : H.E) :
    ⟪orderedPure y (orderedPower S j h), orderedSplit S 1 j (datedFlightWeight S T N u r A 0)⟫_ℂ =
      ∑ i ∈ A, ⟪y, u i⟫_ℂ * ∏ l ∈ A.erase i, ⟪orderedPower S 1 h, u l⟫_ℂ := by
  let W := datedFlightWeight S T N u r A 0
  let X := (crossingAppend (orderedPower S j h)).adjoint (orderedSplit S 1 j W)
  let Y := ∑ i ∈ A, (∏ l ∈ A.erase i, ⟪orderedPower S 1 h, u l⟫_ℂ) • u i
  have hX (b : H.E) : ⟪b, X⟫_ℂ =
      ⟪orderedPure b (orderedPower S j h), orderedSplit S 1 j W⟫_ℂ := by
    dsimp only [X]
    rw [ContinuousLinearMap.adjoint_inner_right, crossingAppend_apply]
  have hY (b : H.E) : ⟪b, Y⟫_ℂ =
      ∑ i ∈ A, ⟪b, u i⟫_ℂ * ∏ l ∈ A.erase i, ⟪orderedPower S 1 h, u l⟫_ℂ := by
    simp only [Y, inner_sum, inner_smul_right, mul_comm]
  have hcount : orderedCount S 1 X = orderedCount S 1 Y := by
    apply datedFlight_count_ext S
    intro a
    rw [hX, hY]
    exact datedFlight_free_split_power S T N u r hu A hN hj h a
  have hYcount : orderedCount S 1 Y = Y := by
    simp only [Y, map_sum, map_smul, hu]
  rw [← hX y, ← hY y]
  calc
    ⟪y, X⟫_ℂ = ⟪orderedCount S 1 y, X⟫_ℂ := by
      rw [hX y, hX (orderedCount S 1 y), datedFlight_split_pair_count]
    _ = ⟪y, Y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, hcount, hYcount]

end QG.Scalar.Scattering
