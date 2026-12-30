import QG.Scalar.Scattering.Products.FieldProduct
import QG.Scalar.Scattering.Products.OrderedLower

/-! Lowering a finite Fock product differentiates one factor at a time. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

/-- Lowering preserves every occupation bound within the input cutoff. -/
theorem fieldProductLower_preserves_low {N m : ℕ} (hm : m ≤ N) (h : realFrameSpace)
    {z : H.E} (hz : z ∈ orderedLow S m) :
    orderedLower S N h z ∈ orderedLow S m := by
  intro k hk
  change ((orderedCount S k).comp (orderedLower S N h)) z = (0 : Op H) z
  apply orderedLow_ext S _ _ ?_ hz
  intro j hj u
  change orderedCount S k (orderedLower S N h (orderedPower S j u)) = 0
  cases j with
  | zero => rw [orderedPower_zero, orderedLower_vac, map_zero]
  | succ j =>
    rw [orderedLower_power S (by omega : j ≤ N), map_smul, orderedPower, orderedCount_count,
      ite_eq_right (by omega : k ≠ j), smul_zero]

private theorem fieldProductLower_coherent_deriv {N : ℕ} {u h : realFrameSpace} {w : H.E}
    (hw : HasDerivAt (fun t : ℝ => S.expVec (configuration (u+t • h))) w 0)
    (hKernel : ∀ v : realFrameSpace, ⟪w, S.expVec (configuration v)⟫_ℂ =
      (⟪h, v⟫_ℝ : ℂ) * Complex.exp (⟪u, v⟫_ℝ : ℂ))
    {z : H.E} (hz : z ∈ orderedLow S N) :
    HasDerivAt (fun t : ℝ => ⟪S.expVec (configuration (u+t • h)), z⟫_ℂ)
      ⟪S.expVec (configuration u), orderedLower S N h z⟫_ℂ 0 := by
  rw [orderedLower_pair S u h hKernel hz]
  simpa only [inner_zero_right, zero_add] using hw.inner ℂ (hasDerivAt_const (0 : ℝ) z)

/-- Within the cutoff, lowering obeys the Leibniz rule for the two-factor join. -/
theorem fieldJoin_lower {N r s : ℕ} (hN : r+s ≤ N) (h : realFrameSpace)
    {a b : H.E} (ha : a ∈ orderedLow S r) (hb : b ∈ orderedLow S s) :
    orderedLower S N h (fieldJoin S r s (orderedPure a b)) =
      fieldJoin S r s (orderedPure (orderedLower S N h a) b) +
      fieldJoin S r s (orderedPure a (orderedLower S N h b)) := by
  have hr : r ≤ N := by omega
  have hs : s ≤ N := by omega
  have hLa := fieldProductLower_preserves_low S hr h ha
  have hLb := fieldProductLower_preserves_low S hs h hb
  apply eqByTotal (config_total S)
  intro u
  obtain ⟨w, hw, hKernel⟩ := orderedTangent S u h
  have hda := fieldProductLower_coherent_deriv S hw hKernel (orderedLow_mono S hr ha)
  have hdb := fieldProductLower_coherent_deriv S hw hKernel (orderedLow_mono S hs hb)
  have hJoin := fieldProductLower_coherent_deriv S hw hKernel
    (orderedLow_mono S hN (fieldJoin_low S r s (orderedPure a b)))
  have hCurve : (fun t : ℝ =>
      ⟪S.expVec (configuration (u+t • h)), fieldJoin S r s (orderedPure a b)⟫_ℂ) =
      fun t => ⟪S.expVec (configuration (u+t • h)), a⟫_ℂ *
        ⟪S.expVec (configuration (u+t • h)), b⟫_ℂ :=
    funext fun t => fieldJoin_pair S ha hb (u+t • h)
  rw [hCurve] at hJoin
  rw [inner_add_right, fieldJoin_pair S hLa hb, fieldJoin_pair S ha hLb]
  simpa only [zero_smul, add_zero] using hJoin.unique (hda.mul hdb)

/-- The product response is the sum obtained by lowering one factor and retaining
the product over its complement. The cutoff counts all factors before lowering. -/
theorem fieldProduct_lower {N r n : ℕ} (h : realFrameSpace) {v : Fin n → H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (A : Finset (Fin n)) (hN : r * A.card ≤ N) :
    orderedLower S N h (fieldProduct S r v A) =
      ∑ i ∈ A, fieldJoin S r (r * (A.erase i).card)
        (orderedPure (orderedLower S N h (v i)) (fieldProduct S r v (A.erase i))) := by
  have hr (i : Fin n) (hi : i ∈ A) : r ≤ N := by
    have hOne : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
    exact (by simpa only [mul_one] using Nat.mul_le_mul_left r hOne : r ≤ r * A.card).trans hN
  apply eqByTotal (config_total S)
  intro u
  obtain ⟨w, hw, hKernel⟩ := orderedTangent S u h
  have hProduct := fieldProductLower_coherent_deriv S hw hKernel
    (orderedLow_mono S hN (fieldProduct_low S r v A))
  have hTerm (i : Fin n) (hi : i ∈ A) :=
    fieldProductLower_coherent_deriv S hw hKernel (orderedLow_mono S (hr i hi) (hv i))
  have hCurve : (fun t : ℝ =>
      ⟪S.expVec (configuration (u+t • h)), fieldProduct S r v A⟫_ℂ) =
      fun t => ∏ i ∈ A, ⟪S.expVec (configuration (u+t • h)), v i⟫_ℂ :=
    funext fun t => fieldProduct_pair S r hv A (u+t • h)
  rw [hCurve] at hProduct
  have hPair := hProduct.unique (HasDerivAt.fun_finsetProd hTerm)
  simp only [zero_smul, add_zero, smul_eq_mul] at hPair
  rw [hPair, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [fieldJoin_pair S (fieldProductLower_preserves_low S (hr i hi) h (hv i))
    (fieldProduct_low S r v (A.erase i)), fieldProduct_pair S r hv (A.erase i), mul_comm]

end QG.Scalar.Scattering
