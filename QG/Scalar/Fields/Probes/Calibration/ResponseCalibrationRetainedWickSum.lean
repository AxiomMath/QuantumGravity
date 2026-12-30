import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices

/-! Enumerating each retained annular list leaves every physical Wick summand unchanged. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private measuredRetained from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices

private theorem retained_createWord {J : Type*} {I : J → Type*} {d : J → ℕ}
    {H : Hilbert} (S : Sectors H) (e : ∀ a, I a → Amp) (he : ∀ a i, Amplitude (e a i))
    (τ : ∀ a, Fin (d a) → I a) (m : ℕ) (r : ℝ) (W : List (Σ a, Fin (d a))) :
    responseCalibrationIndexedCreateWord S (fun a i => e a (τ a i)) (fun a i => he a (τ a i)) m r W =
      responseCalibrationIndexedCreateWord S e he m r (W.map fun w => ⟨w.1, τ w.1 w.2⟩) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [responseCalibrationIndexedCreateWord, List.map_cons, List.length_map, ih]

private def retainedEnum {J : Type*} {I : J → Type*} (T : ∀ a, Finset (I a)) (a : J) :
    Fin (T a).card ≃ ↥(T a) := (Fintype.equivFinOfCardEq (Fintype.card_coe (T a))).symm

/-- The finite sum extracted from the measured decomposition equals the sum
over the enumerated retained modes in the indexed coherent price. -/
theorem responseCalibration_retained_wick_sum {J : Type*} {I : J → Type*}
    {H : Hilbert} (S : Sectors H) (e : ∀ a, I a → Amp) (he : ∀ a i, Amplitude (e a i))
    (T : ∀ a, Finset (I a)) {k l : ℕ} (P : Fin k → J) (Q : Fin l → J) (m : ℕ) (r : ℝ)
    (coef : ((∀ i, I (Q i)) × (∀ i, I (P i))) → ℂ) (x y : H.E) :
    let τ (a : J) (i : Fin (T a).card) := (retainedEnum T a i).val
    let coefFin (w : (∀ i, Fin (T (Q i)).card) × (∀ i, Fin (T (P i)).card)) :=
      coef (fun i => τ (Q i) (w.1 i), fun i => τ (P i) (w.2 i))
    (∑ w ∈ measuredRetained P Q T, responseCalibrationIndexedWickTerm S e he P Q m r coef x y w) =
      ∑ w, responseCalibrationIndexedWickTerm S
        (fun a i => e a (τ a i)) (fun a i => he a (τ a i)) P Q m r coefFin x y w := by
  classical
  intro τ coefFin
  let φ := Equiv.prodCongr (Equiv.piCongrRight fun i => retainedEnum T (Q i))
    (Equiv.piCongrRight fun i => retainedEnum T (P i))
  unfold measuredRetained
  rw [Finset.sum_map]
  symm
  refine Fintype.sum_equiv φ _ _ fun w => ?_
  simp only [responseCalibrationIndexedWickTerm, retained_createWord, List.map_ofFn]
  rfl

end QG.Scalar.Fields
