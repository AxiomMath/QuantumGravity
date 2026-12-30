import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledCoordinateValue
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedContraction

/-! Reindex the same translated probe words by measured annulus and finite list. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

private def measuredWordMap {J K : Type*} {I : K → Type*} (g : J → K) :
    (Σ j, I (g j)) → Σ k, I k := fun a => ⟨g a.1, a.2⟩

private theorem measured_createWord_map {J K : Type*} {I : K → Type*}
    {H : Hilbert} (S : Sectors H) (e : ∀ k, I k → Amp) (he : ∀ k z, Amplitude (e k z))
    (g : J → K) (m : ℕ) (r : ℝ) (L : List (Σ j, I (g j))) :
    responseCalibrationIndexedCreateWord S (fun j => e (g j)) (fun j => he (g j)) m r L =
      responseCalibrationIndexedCreateWord S e he m r (L.map (measuredWordMap g)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [responseCalibrationIndexedCreateWord, List.map_cons, List.length_map, ih]
    rfl

private theorem measured_wickTerm_map {J K : Type*} {I : K → Type*}
    {H : Hilbert} (S : Sectors H) (e : ∀ k, I k → Amp) (he : ∀ k z, Amplitude (e k z))
    (g : J → K) {k l : ℕ} (P : Fin k → J) (Q : Fin l → J) (m : ℕ) (r : ℝ)
    (C : ((∀ t, I (g (Q t))) × (∀ t, I (g (P t)))) → ℂ) (x y : H.E)
    (w : (∀ t, I (g (Q t))) × (∀ t, I (g (P t)))) :
    responseCalibrationIndexedWickTerm S (fun j => e (g j)) (fun j => he (g j)) P Q m r C x y w =
    responseCalibrationIndexedWickTerm S e he (g ∘ P) (g ∘ Q) m r C x y w := by
  simp only [responseCalibrationIndexedWickTerm, measured_createWord_map, List.map_ofFn,
    Function.comp_apply]
  rfl

private def measuredRetained {J : Type*} {I : J → Type*} {k l : ℕ}
    (P : Fin k → J) (Q : Fin l → J) (T : ∀ j, Finset (I j)) :
    Finset ((∀ t, I (Q t)) × (∀ t, I (P t))) :=
  (Finset.univ : Finset ((∀ t, ↥(T (Q t))) × (∀ t, ↥(T (P t))))).map
    ⟨fun w => (fun t => (w.1 t).val, fun t => (w.2 t).val), by
        intro u v h
        exact Prod.ext (funext fun t => Subtype.ext (congrFun (congrArg Prod.fst h) t))
          (funext fun t => Subtype.ext (congrFun (congrArg Prod.snd h) t))⟩

private theorem measured_mem_retained {J : Type*} {I : J → Type*} {k l : ℕ}
    (P : Fin k → J) (Q : Fin l → J) (T : ∀ j, Finset (I j))
    (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :
    w ∈ measuredRetained P Q T ↔ (∀ t, w.1 t ∈ T (Q t)) ∧ (∀ t, w.2 t ∈ T (P t)) := by
  constructor
  · rintro hw
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨fun t => (u.1 t).property, fun t => (u.2 t).property⟩
  · rintro ⟨hQ, hP⟩
    exact Finset.mem_map.mpr ⟨(fun t => ⟨w.1 t, hQ t⟩, fun t => ⟨w.2 t, hP t⟩),
      Finset.mem_univ _, rfl⟩

private theorem measured_fiveSlotEquiv_left {s : Fin 3 → ℝ} {t : ℝ}
    {I : ℝ → Type*} {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (w : (∀ u, I (responseCalibrationFiveScales t s (ω (.inl u)))) ×
         (∀ u, I (responseCalibrationFiveScales t s (ω (.inr u))))) (i : Fin l) :
    responseCalibrationFiveSlotEquiv (t := t) (s := s) ω w (ω (.inl i)) = w.1 i := by
  simp [responseCalibrationFiveSlotEquiv, Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi]

private theorem measured_fiveSlotEquiv_right {s : Fin 3 → ℝ} {t : ℝ}
    {I : ℝ → Type*} {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (w : (∀ u, I (responseCalibrationFiveScales t s (ω (.inl u)))) ×
         (∀ u, I (responseCalibrationFiveScales t s (ω (.inr u))))) (i : Fin k) :
    responseCalibrationFiveSlotEquiv (t := t) (s := s) ω w (ω (.inr i)) = w.2 i := by
  simp [responseCalibrationFiveSlotEquiv, Equiv.piCongrLeft_apply_apply, Equiv.sumPiEquivProdPi]

private theorem measured_amplitudes_eq {s : Fin 3 → ℝ} {t : ℝ}
    {I : ℝ → Type*} {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (e : ∀ a, I a → Amp)
    (w : (∀ u, I (responseCalibrationFiveScales t s (ω (.inl u)))) ×
         (∀ u, I (responseCalibrationFiveScales t s (ω (.inr u))))) :
    responseCalibrationCoordinateAmplitudes ω (fun i => e (responseCalibrationFiveScales t s i)) w.1 w.2 =
      fun i => e (responseCalibrationFiveScales t s i)
        (responseCalibrationFiveSlotEquiv (t := t) (s := s) ω w i) := by
  funext i
  obtain ⟨a, rfl⟩ := ω.surjective i
  cases a
  · simp [responseCalibrationCoordinateAmplitudes, measured_fiveSlotEquiv_left]
  · simp [responseCalibrationCoordinateAmplitudes, measured_fiveSlotEquiv_right]

private theorem measured_all_retained {s : Fin 3 → ℝ} {t : ℝ}
    {I : ℝ → Type*} {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) (T : ∀ a, Finset (I a))
    (w : (∀ u, I (responseCalibrationFiveScales t s (ω (.inl u)))) ×
         (∀ u, I (responseCalibrationFiveScales t s (ω (.inr u))))) :
    w ∈ measuredRetained (fun i => responseCalibrationFiveScales t s (ω (.inr i)))
        (fun i => responseCalibrationFiveScales t s (ω (.inl i))) T ↔
      ∀ i, responseCalibrationFiveSlotEquiv (t := t) (s := s) ω w i ∈ T (responseCalibrationFiveScales t s i) := by
  rw [measured_mem_retained]
  constructor
  · rintro ⟨h₀, h₁⟩ i
    obtain ⟨a, rfl⟩ := ω.surjective i
    cases a
    · rw [measured_fiveSlotEquiv_left]
      exact h₀ _
    · rw [measured_fiveSlotEquiv_right]
      exact h₁ _
  · intro h
    exact ⟨fun i => measured_fiveSlotEquiv_left ω w i ▸ h (ω (.inl i)),
      fun i => measured_fiveSlotEquiv_right ω w i ▸ h (ω (.inr i))⟩

end QG.Scalar.Fields
