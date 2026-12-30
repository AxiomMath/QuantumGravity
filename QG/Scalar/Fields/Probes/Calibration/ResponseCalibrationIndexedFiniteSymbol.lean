import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedLeadingBound

/-! The coherent symbol of the finite indexed middle term uses the same divided slots. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private measuredScalar from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteSymbol

/-- Reordering the finite choices into outgoing and incoming words leaves the
orientation, the selected amplitudes and all five divisors unchanged. -/
theorem responseCalibration_indexed_finite_symbol
    (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) (b : Space3) {r t : ℝ} (hr : r ≠ 0) (ht : 0 < t)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (lo : Fin l) (ki : Fin k) (hout : ω.symm 0 = .inl lo) (hin : ω.symm 1 = .inr ki)
    (mark : Fin 5 → Option Bool)
    {J : Type*} (dim : J → ℕ) (slot : Fin 5 → J)
    (e : ∀ i, Fin (dim (slot i)) → Amp) (he : ∀ i a, Amplitude (e i a))
    (z : ∀ a, Fin (dim a) → ℂ) :
    let P (i : Fin k) := slot (ω (.inr i))
    let Q (i : Fin l) := slot (ω (.inl i))
    let out (i : Fin 5) := responseCalibrationRowSigns ω (.inr i)
    let V (a : Fin 5 → Amp) := responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark a
    let coef (w : (∀ i, Fin (dim (Q i))) × (∀ i, Fin (dim (P i)))) :=
      V (responseCalibrationCoordinateAmplitudes ω e w.1 w.2) * (r : ℂ)^5
    V (fun i => ∑ a, z (slot i) a • e i a) =
      ∑ w, coef w * ((∏ i, z (P i) (w.2 i) / (r : ℂ)) * ∏ i, conj (z (Q i) (w.1 i)) / (r : ℂ)) := by
  classical
  intro P Q out V coef
  let I (i : Fin 5) := Fin (dim (slot i))
  let D := (∀ i, I (ω (.inl i))) × (∀ i, I (ω (.inr i)))
  let φ : D ≃ (∀ i, I i) :=
    (Equiv.sumPiEquivProdPi (fun a => I (ω a))).symm.trans (Equiv.piCongrLeft I ω)
  have hLeft (w : D) (i : Fin l) : φ w (ω (.inl i)) = w.1 i := by
    simp [φ, Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi]
  have hRight (w : D) (i : Fin k) : φ w (ω (.inr i)) = w.2 i := by
    simp [φ, Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi]
  have hAmp (w : D) : (fun i => e i (φ w i)) = responseCalibrationCoordinateAmplitudes ω e w.1 w.2 := by
    funext i
    obtain ⟨u, rfl⟩ := ω.surjective i
    cases u
    · simp [responseCalibrationCoordinateAmplitudes, hLeft]
    · simp [responseCalibrationCoordinateAmplitudes, hRight]
  have hSlots : l + k = 5 := by
    have h := Fintype.card_congr ω
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  have hSign0 : out 0 = true := by simp [out, responseCalibrationRowSigns, hout]
  have hSign1 : out 1 = false := by simp [out, responseCalibrationRowSigns, hin]
  have hFinite := responseCalibration_orientedFive_finite_symbol c j hρ hμ hρ₁ hμ₁ hg b hr ht
    s hs out hSign0 hSign1 mark e he (fun i => z (slot i))
  change V _ = _ at hFinite
  rw [hFinite]
  symm
  refine Fintype.sum_equiv φ _ _ fun w => ?_
  rw [hAmp]
  have hProd : (∏ i, measuredScalar (out i) (z (slot i) (φ w i))) =
      (∏ i : Fin l, conj (z (Q i) (w.1 i))) * ∏ i : Fin k, z (P i) (w.2 i) := by
    rw [← Fintype.prod_equiv ω (fun u => measuredScalar (out (ω u)) (z (slot (ω u)) (φ w (ω u))))
      (fun i => measuredScalar (out i) (z (slot i) (φ w i))) (fun _ => rfl), Fintype.prod_sum_type]
    simp [hLeft, hRight, measuredScalar, out, responseCalibrationRowSigns, P, Q]
  rw [hProd]
  dsimp only [coef]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_mul_div_comm, ← pow_add, Nat.add_comm k l, hSlots]
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  change V _ * (r : ℂ)^5 * (_ / (r : ℂ)^5) = V _ * _
  field_simp

end QG.Scalar.Fields
