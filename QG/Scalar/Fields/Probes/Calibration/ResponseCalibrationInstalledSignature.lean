import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMatrix
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarizationUniqueness

/-! Exact multiplicity and half factors in the original scattering table. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel
open private trialSlotProject trialSlotProject_apply from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private trialSlotProject_add trialSlotProject_zero trialSlotProject_of_eigen
  trialSignatureProject_zero from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarizationUniqueness

private abbrev slots : List (Fin 3) := List.finRange 3

private theorem installedSignature_of_eigen (ε η : Fin 3 → Bool) {A : TrialTaylorForm 3}
    (h : ∀ t, TrialSlotEigen A t (η t)) :
    trialSignatureProject slots ε A = if ε = η then A else 0 := by
  rw [trialSignatureProject_of_eigen _ _ _ h]
  have hEq : (∀ t ∈ slots, ε t = η t) ↔ ε = η :=
    ⟨fun h => funext fun t => h t (by simp), fun h t _ => congrFun h t⟩
  by_cases he : ε = η
  · rw [ite_eq_left he, ite_eq_left (hEq.mpr he)]
  · rw [ite_eq_right he, ite_eq_right (mt hEq.mp he)]

private theorem installedSignature_slot_project (ε : Fin 3 → Bool) (t : Fin 3) (b : Bool)
    (A : TrialTaylorForm 3) :
    trialSignatureProject slots ε (trialSlotProject t b A) =
      if ε t = b then trialSignatureProject slots ε A else 0 := by
  obtain ⟨ls, hSum, he⟩ := exists_trialPolarization A
  rw [← hSum]
  clear hSum A
  induction ls with
  | nil => simp [trialSlotProject_zero, trialSignatureProject_zero]
  | cons e ls ih =>
    simp only [List.map_cons, List.sum_cons, trialSlotProject_add, trialSignatureProject_add]
    rw [ih (fun x hx => he x (List.mem_cons_of_mem e hx))]
    have hEig := he e List.mem_cons_self
    rw [trialSlotProject_of_eigen t b (e.1 t) (hEig t)]
    by_cases hε : ε t = b
    · rw [ite_eq_left hε, ite_eq_left hε]
      by_cases hb : b = e.1 t
      · rw [ite_eq_left hb]
      · have hne : ε ≠ e.1 := fun h => hb (hε.symm.trans (congrFun h t))
        rw [ite_eq_right hb, trialSignatureProject_zero, installedSignature_of_eigen ε e.1 hEig, ite_eq_right hne]
    · rw [ite_eq_right hε, ite_eq_right hε, add_zero]
      by_cases hb : b = e.1 t
      · have hne : ε ≠ e.1 := fun h => hε ((congrFun h t).trans hb.symm)
        rw [ite_eq_left hb, installedSignature_of_eigen ε e.1 hEig, ite_eq_right hne]
      · rw [ite_eq_right hb, trialSignatureProject_zero]

private theorem installedSignature_real_smul (ε : Fin 3 → Bool) (a : ℝ)
    (A : TrialTaylorForm 3) :
    trialSignatureProject slots ε (a • A) = a • trialSignatureProject slots ε A := by
  generalize slots = l
  induction l with
  | nil => rfl
  | cons t l ih =>
    change trialSlotProject t (ε t) (trialSignatureProject l ε (a • A)) =
      a • trialSlotProject t (ε t) (trialSignatureProject l ε A)
    rw [ih]
    ext v
    simp only [trialSlotProject_apply, smul_apply, Complex.real_smul]
    ring

private theorem installedSignature_of_closure {A T : TrialTaylorForm 3}
    (h : TrialPolarizationClosure A T) (ε : Fin 3 → Bool) :
    trialSignatureProject slots ε T = 0 ∨
      ∃ d : ℕ, trialSignatureProject slots ε T =
        ((1/2 : ℝ)^d) • trialSignatureProject slots ε A := by
  induction h with
  | base => exact Or.inr ⟨0, by rw [pow_zero, one_smul]⟩
  | @project t b T h ih =>
    rw [installedSignature_slot_project]
    by_cases hb : ε t = b
    · simpa only [ite_eq_left hb] using ih
    · exact Or.inl (ite_eq_right hb)
  | @half T h ih =>
    rw [installedSignature_real_smul]
    rcases ih with ih | ⟨d,hd⟩
    · exact Or.inl (by rw [ih]; exact smul_zero (A := TrialTaylorForm 3) (1/2 : ℝ))
    · exact Or.inr ⟨d+1, by rw [hd, smul_smul, pow_succ']⟩

/-- A selected scattering term is zero or an exact power-of-one-half multiple of the
complete-signature component of the installed real cubic. -/
theorem installedSelectedSignature (c : Constants) {j : ℕ} (B : Assignment j)
    (e : {e // e ∈ terms c B}) :
    e.val.2 = 0 ∨ ∃ d : ℕ, e.val.2 =
      ((1/2 : ℝ)^d) • trialSignatureProject slots e.val.1 ((assignedMask B.2.2).term c).form := by
  have hE := (terms_spec c B).1 e.val e.property
  have hP : trialSignatureProject slots e.val.1 e.val.2 = e.val.2 := by
    rw [installedSignature_of_eigen _ _ hE, ite_eq_left rfl]
  have hC := ((assignedMask B.2.2).term c).polarization_closure e.val e.property
  simpa only [hP] using installedSignature_of_closure hC e.val.1

/-- The exact sum of installed terms and their paired conjugates at
one original signature retains each occurrence of the selected list. -/
theorem installedPairedSignature_sum (c : Constants) {j : ℕ} (B : Assignment j)
    (ε : Fin 3 → Bool) :
    trialSignatureProject slots ε ((assignedMask B.2.2).term c).form =
      ((terms c B).map fun e =>
        (if ε = e.1 then e.2 else 0) +
        (if ε = (fun t => !e.1 t) then trialConjugateForm e.2 else 0)).sum := by
  have hE := (terms_spec c B).1
  rw [← (terms_spec c B).2]
  generalize terms c B = ls at *
  clear c B
  induction ls with
  | nil => simp [trialSignatureProject_zero]
  | cons e ls ih =>
    simp only [List.map_cons, List.sum_cons, trialSignatureProject_add]
    rw [installedSignature_of_eigen ε e.1 (hE e List.mem_cons_self),
      installedSignature_of_eigen ε (fun t => !e.1 t)
        (fun t => trialConjugateForm_eigen (hE e List.mem_cons_self t)),
      ih (fun t ht => hE t (List.mem_cons_of_mem e ht))]

end QG.Scalar.Scattering.ParticleCalibration
