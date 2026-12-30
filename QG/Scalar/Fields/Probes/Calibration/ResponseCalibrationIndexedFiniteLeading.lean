import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteSymbol

/-! Read the existing coherent estimate on the same indexed divided Wick words as the measured tail. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private createWord_reindex from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationIndexedRemoval

/-- Finite coherent contraction in the indexing of the original endpoint removal arrays. -/
theorem responseCalibration_indexed_finite_wick_le {J : Type*} [Fintype J] [DecidableEq J]
    (dim : J → ℕ) {H : Hilbert} (S : Sectors H)
    (e : ∀ a, Fin (dim a) → Amp) (he : ∀ a i, Amplitude (e a i))
    (ho : ∀ u v : Σ a, Fin (dim a), pairAmp (e u.1 u.2) (e v.1 v.2) = if u = v then 1 else 0)
    (A : J → Set Space3) (hA : ∀ a, MeasurableSet (A a))
    (hs : ∀ a i, ∀ᵐ p ∂volume, p ∉ A a → e a i p = 0)
    (hd : ∀ a b, a ≠ b → Disjoint (A a) (A b))
    {k l : ℕ} (hdeg : k + l = 5) (P : Fin k → J) (Q : Fin l → J)
    (m : ℕ) {r M C : ℝ} (hr : 0 < r) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (coef : ((∀ i, Fin (dim (Q i))) × (∀ i, Fin (dim (P i)))) → ℂ)
    (s : J → ℝ) (hS : ∀ j, 0 ≤ s j) (slot : Fin 5 → J)
    (nx ny : J → ℕ) (hscale : ∀ j, (nx j + 5 : ℕ) ≤ (M*r)^2) (x y : H.E)
    (hx : countNumberSector S (m+k) x = x) (hy : countNumberSector S (m+l) y = y)
    (hnx : ∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(nx a : ℝ)} x = x)
    (hny : ∀ a, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(ny a : ℝ)} y = y)
    (hF : ∀ z : ∀ a, Fin (dim a) → ℂ, ‖∑ w, coef w *
        ((∏ i, z (P i) (w.2 i) / (r : ℂ)) * ∏ i, conj (z (Q i) (w.1 i)) / (r : ℂ))‖ ≤
        C * ∏ i, Real.sqrt (s (slot i)) * Real.sqrt (responseCalibrationRadiusSq (z (slot i))) / r) :
    let mult (a : J) := (Finset.univ.filter (fun i => slot i = a)).card
    ‖∑ w, responseCalibrationIndexedWickTerm S e he P Q m r coef x y w‖ ≤
      (C * Real.sqrt (∏ a, ((s a / r^2) * (nx a + dim a + mult a : ℕ))^mult a) +
        (∑ w, ‖coef w‖) * (6 * M^5 / r^2)) * (‖x‖ * ‖y‖) := by
  classical
  intro mult
  let D := (∀ i, Fin (dim (Q i))) × (∀ i, Fin (dim (P i)))
  let d := Fintype.card (Σ a, Fin (dim a))
  let ρ : (Σ a, Fin (dim a)) ≃ Fin d := Fintype.equivFin _
  let f (i : Fin d) := e (ρ.symm i).1 (ρ.symm i).2
  let hf (i : Fin d) : Amplitude (f i) := he _ _
  have hfo (i j : Fin d) : pairAmp (f i) (f j) = if i = j then 1 else 0 := by
    rw [show pairAmp (f i) (f j) = _ from ho (ρ.symm i) (ρ.symm j)]
    simp only [ρ.symm.injective.eq_iff]
  have hfs (a : J) (i : Fin (dim a)) : ∀ᵐ p ∂volume, p ∉ A a → f (ρ ⟨a, i⟩) p = 0 := by
    have hfρ : f (ρ ⟨a, i⟩) = e a i :=
      congrArg (fun w : Σ a, Fin (dim a) => e w.1 w.2) (ρ.symm_apply_apply ⟨a, i⟩)
    rw [hfρ]
    exact hs a i
  let p (w : D) (i : Fin k) : Σ a, Fin (dim a) := ⟨P i, w.2 i⟩
  let q (w : D) (i : Fin l) : Σ a, Fin (dim a) := ⟨Q i, w.1 i⟩
  have hSymbol (z : ∀ a, Fin (dim a) → ℂ) :
      ‖∑ w : D, coef w * responseCalibrationDividedMonomial (fun a => Fin (dim a))
        (responseCalibrationWordCount dim (List.ofFn (p w)))
        (responseCalibrationWordCount dim (List.ofFn (q w))) r z‖ ≤
        C * ∏ i, Real.sqrt (s (slot i)) * Real.sqrt (responseCalibrationRadiusSq (z (slot i))) / r := by
    simpa only [responseCalibration_word_symbol, List.map_ofFn, List.prod_ofFn, Function.comp_apply, p, q]
      using hF z
  have hMain := responseCalibration_finite_wick_le dim S f hf hfo ρ A hA hfs hd hdeg
    m hr hM hC (Finset.univ : Finset D) coef p q s hS slot nx ny hscale x y hx hy hnx hny hSymbol
  have hWord (W : List (Σ a, Fin (dim a))) :
      responseCalibrationCreateWord dim S f hf ρ m r W =
        responseCalibrationIndexedCreateWord S e he m r W := by
    have h := createWord_reindex S e he dim (fun _ i => i) ρ m r W
    have hmap : W.map (fun a => (⟨a.1, a.2⟩ : Σ a, Fin (dim a))) = W := List.map_id W
    rwa [hmap] at h
  simp only [sum_apply, inner_sum, smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, hWord]
    at hMain
  simpa only [responseCalibrationIndexedWickTerm, p, q, ContinuousLinearMap.adjoint_inner_left]
    using hMain

end QG.Scalar.Fields
