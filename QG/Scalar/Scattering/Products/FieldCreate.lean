import QG.Scalar.Scattering.Products.FieldProductLeading
import QG.Scalar.Scattering.Products.FieldProductLower
import QG.Scalar.Scattering.Products.OrderedCrossing
import QG.Scalar.Scattering.Products.OrderedRecover
import QG.Scalar.Scattering.Products.OrderedRecursion

/-! Creation-only recovery for products of one- and two-particle inputs. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private crossingSplit crossing_create from QG.Scalar.Scattering.Products.OrderedCrossing
open private orderedLower_output_count from QG.Scalar.Scattering.Products.OrderedRecover

variable {H : Hilbert} (S : Sectors H)

/-- The first term in the crossed response opens the input leg and joins one output leg. -/
def fieldCreate (T : Op H) (N : ℕ) :
    OrderedTensor H.E H.E →L[ℂ] OrderedTensor H.E H.E :=
  let I := ContinuousLinearMap.id ℂ H.E
  let Λ := orderedOpening S T
  let K := crossingSplit S N
  orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L orderedTensorMap Λ I

private theorem fieldCreate_count_two (a : H.E) :
    orderedCount S 2 (orderedCount S 2 a) = orderedCount S 2 a := by
  rw [orderedCount_count, ite_eq_left rfl]

private theorem fieldCreate_vac_orthogonal {k : ℕ} (hk : k ≠ 0) {a : H.E}
    (ha : orderedCount S k a = a) : ⟪S.vac, a⟫_ℂ = 0 := by
  have hv : orderedCount S 0 S.vac = S.vac := by
    rw [← orderedPower_zero S 0, orderedCount_power]
  simpa only [hv, ha] using orderedCount_orthogonal S hk.symm S.vac a

private theorem fieldCreate_lower_single (N : ℕ) (h : realFrameSpace) {a : H.E}
    (ha : orderedCount S 1 a = a) :
    orderedLower S N h a = ⟪orderedPower S 1 h, a⟫_ℂ • S.vac := by
  let R := (innerSL ℂ (orderedPower S 1 h)).smulRight S.vac
  change orderedLower S N h a = R a
  apply orderedLow_ext S (orderedLower S N h) R ?_ (orderedLow_of_count S le_rfl ha)
  intro k hk u
  change orderedLower S N h (orderedPower S k u) =
    ⟪orderedPower S 1 h, orderedPower S k u⟫_ℂ • S.vac
  cases k with
  | zero =>
    rw [orderedPower_orthogonal S (by decide : 1 ≠ 0), zero_smul, orderedPower_zero,
      orderedLower_vac]
  | succ k =>
    have hk' : k = 0 := by omega
    subst k
    rw [orderedLower_power S (Nat.zero_le N), orderedPower_zero, orderedPower_inner,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]

/-- Lowering the free single gives a vacuum coefficient, and lowering the fitted
pair gives the contraction of its opening. -/
theorem fieldCreate_lower_input (T : Op H) {N : ℕ} (hN : 1 ≤ N) (h : realFrameSpace)
    {a : H.E} (ha : orderedCount S 1 a = a) (b : H.E) :
    orderedLower S N h (a + Complex.I • orderedCount S 2 (T b)) =
      ⟪orderedPower S 1 h, a⟫_ℂ • S.vac +
        Complex.I • (orderedInsert (orderedPower S 1 h)).adjoint (orderedOpening S T b) := by
  rw [map_add, map_smul, fieldCreate_lower_single S N h ha]
  congr 1
  exact congrArg (Complex.I • ·) (orderedLower_count S hN h (T b))

private theorem fieldCreate_opening_count (T : Op H) {N : ℕ} (hN : 2 ≤ N)
    (h : realFrameSpace) (b : H.E) :
    let q := (orderedInsert (orderedPower S 1 h)).adjoint (orderedOpening S T b)
    orderedCount S 1 q = q := by
  intro q
  have hL : orderedLower S N h (orderedCount S 2 (T b)) = q :=
    orderedLower_count S (by omega : 1 ≤ N) h (T b)
  have hv := orderedLow_of_count S hN (fieldCreate_count_two S (T b))
  rw [← hL, orderedLower_output_count S (by omega : 1 ≤ N) h hv, fieldCreate_count_two]

private theorem fieldCreate_crossing_pair {N : ℕ} {a b : H.E}
    (ha : orderedCount S 1 a = a) (hb : b ∈ orderedLow S N) (u : realFrameSpace) :
    ⟪S.expVec (configuration u), (crossingSplit S N).adjoint (orderedPure a b)⟫_ℂ =
      ⟪S.expVec (configuration u), a⟫_ℂ * ⟪S.expVec (configuration u), b⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [crossingSplit, sum_apply, sum_inner, orderedSplit_exp, orderedPure_inner,
    ← Finset.mul_sum, orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
    ← inner_sum, orderedLow_sum S hb, ha]

private theorem fieldCreate_contract (T : Op H) (N : ℕ) (h : realFrameSpace) (b z : H.E) :
    (orderedInsert (orderedPower S 1 h)).adjoint (fieldCreate S T N (orderedPure b z)) =
      (crossingSplit S N).adjoint
        (orderedPure ((orderedInsert (orderedPower S 1 h)).adjoint (orderedOpening S T b)) z) := by
  simp only [fieldCreate, ContinuousLinearMap.comp_apply, orderedTensorMap_pure,
    ContinuousLinearMap.id_apply, crossing_create]

private theorem fieldCreate_input_low (T : Op H) {a : H.E} (ha : orderedCount S 1 a = a)
    (b : H.E) : a + Complex.I • orderedCount S 2 (T b) ∈ orderedLow S 2 :=
  Submodule.add_mem _ (orderedLow_of_count S (by decide : 1 ≤ 2) ha)
    (Submodule.smul_mem _ _ (orderedLow_of_count S le_rfl (fieldCreate_count_two S (T b))))

private theorem fieldCreate_join_lower (T : Op H) {N m : ℕ} (hN : 2 ≤ N) (hm : m ≤ N)
    (h : realFrameSpace) {a z : H.E} (ha : orderedCount S 1 a = a) (hz : z ∈ orderedLow S m)
    (b : H.E) :
    fieldJoin S 2 m
      (orderedPure (orderedLower S N h (a + Complex.I • orderedCount S 2 (T b))) z) =
      (orderedInsert (orderedPower S 1 h)).adjoint
        (orderedPure a z + (Complex.I • fieldCreate S T N) (orderedPure b z)) := by
  have hLow := fieldProductLower_preserves_low S hN h (fieldCreate_input_low S T ha b)
  apply eqByTotal (config_total S)
  intro u
  rw [fieldJoin_pair S hLow hz, fieldCreate_lower_input S T (by omega) h ha b,
    inner_add_right, inner_smul_right, inner_smul_right, map_add, smul_apply, map_smul,
    orderedInsert_adjoint, fieldCreate_contract, inner_add_right, inner_smul_right,
    inner_smul_right, fieldCreate_crossing_pair S (fieldCreate_opening_count S T hN h b)
      (orderedLow_mono S hm hz)]
  have hv : ⟪S.expVec (configuration u), S.vac⟫_ℂ = 1 := by
    rw [← orderedPower_zero S 0, orderedPower_exp, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
  rw [hv, mul_one, add_mul, mul_assoc]

private theorem fieldCreate_pure_zero_left (a : H.E) : orderedPure (0 : H.E) a = 0 := by
  simp [orderedPure]

/-- A nonempty product of the single and fitted pair components is the recovery of
its creation-only tensor response at any common cutoff containing the product. -/
theorem fieldProduct_create (T : Op H) {n N : ℕ} (u r : Fin n → H.E)
    (hu : ∀ i, orderedCount S 1 (u i) = u i) (A : Finset (Fin n))
    (hA : A ≠ ∅) (hN : 2 * A.card ≤ N) :
    let v := fun i => u i + Complex.I • orderedCount S 2 (T (r i))
    let d := fieldProduct S 2 v
    d A = orderedRecover S N (orderedTensorResponse (H := H)
      (Complex.I • fieldCreate S T N) 0 u r d A) := by
  intro v d
  have hAcard : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hN₂ : 2 ≤ N := by omega
  have hv (i : Fin n) : v i ∈ orderedLow S 2 := fieldCreate_input_low S T (hu i) (r i)
  have hVac (i : Fin n) : ⟪S.vac, v i⟫_ℂ = 0 := by
    simp only [v, inner_add_right, inner_smul_right, fieldCreate_vac_orthogonal S (by decide : 1 ≠ 0)
      (hu i), fieldCreate_vac_orthogonal S (by decide : 2 ≠ 0) (fieldCreate_count_two S (T (r i))),
      mul_zero, add_zero]
  have ho : ⟪S.vac, d A⟫_ℂ = 0 := by
    have he := fieldProduct_leading S 2 hv hVac A 0 (Nat.zero_le _) (0 : realFrameSpace)
    rwa [orderedPower_zero, ite_eq_right (ne_of_lt hAcard)] at he
  refine (orderedRecover_eq S (orderedLow_mono S hN (fieldProduct_low S 2 v A)) ho _ ?_).symm
  intro h
  rw [fieldProduct_lower S h hv A hN,
    orderedTensorResponse, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm : 2 * (A.erase i).card ≤ N :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.erase_subset i A))).trans hN
  simp only [zero_apply, fieldCreate_pure_zero_left, Finset.sum_const_zero, add_zero]
  exact fieldCreate_join_lower S T hN₂ hm h (hu i) (fieldProduct_low S 2 v (A.erase i)) (r i)

end QG.Scalar.Scattering
