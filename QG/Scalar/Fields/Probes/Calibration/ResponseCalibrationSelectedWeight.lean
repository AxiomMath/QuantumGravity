import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledSignature

/-! The original selected-list coefficients with their multiplicities. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel
open private trialSlotProject trialSlotProject_apply trialSlotSign from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

def installedSignatureForm (c : Constants) {j : ℕ} (B : Assignment j)
    (ε : Fin 3 → Bool) : TrialTaylorForm 3 :=
  trialSignatureProject (List.finRange 3) ε ((assignedMask B.2.2).term c).form

/-- Read the original coefficient from the closure of the chosen list
term. Zero terms contribute zero even when their underlying signature
form also vanishes. -/
def responseCalibrationSelectedWeight (c : Constants) {j : ℕ} (B : Assignment j)
    (e : {e // e ∈ terms c B}) : ℝ :=
  if h : e.val.2 = 0 then 0
  else (1/2 : ℝ)^((installedSelectedSignature c B e).resolve_left h).choose

theorem responseCalibration_selectedWeight_nonneg (c : Constants) {j : ℕ} (B : Assignment j)
    (e : {e // e ∈ terms c B}) :
    0 ≤ responseCalibrationSelectedWeight c B e := by
  unfold responseCalibrationSelectedWeight
  split <;> positivity

theorem responseCalibration_selectedWeight_form (c : Constants) {j : ℕ} (B : Assignment j)
    (e : {e // e ∈ terms c B}) :
    e.val.2 = responseCalibrationSelectedWeight c B e • installedSignatureForm c B e.val.1 := by
  unfold responseCalibrationSelectedWeight
  split
  · rename_i h
    exact h.trans (zero_smul ℝ (installedSignatureForm c B e.val.1)).symm
  · rename_i h
    exact ((installedSelectedSignature c B e).resolve_left h).choose_spec

private theorem conjugate_signature (a : TrialTaylorForm 3) (l : List (Fin 3))
    (ε : Fin 3 → Bool) :
    trialConjugateForm (trialSignatureProject l ε a) =
      trialSignatureProject l (fun i => !ε i) (trialConjugateForm a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change trialConjugateForm (trialSlotProject i (ε i) (trialSignatureProject l ε a)) =
      trialSlotProject i (!ε i) (trialSignatureProject l (fun i => !ε i) (trialConjugateForm a))
    rw [← ih]
    ext v
    simp only [trialConjugateForm_apply, trialSlotProject_apply, map_div₀, map_sub, map_mul,
      map_ofNat]
    cases ε i <;> simp [trialSlotSign]

private theorem selectedWeight_conjugate (c : Constants) {j : ℕ} (B : Assignment j)
    (e : {e // e ∈ terms c B}) :
    trialConjugateForm e.val.2 =
      responseCalibrationSelectedWeight c B e • installedSignatureForm c B (fun i => !e.val.1 i) := by
  have hr : trialConjugateForm ((assignedMask B.2.2).term c).form =
      ((assignedMask B.2.2).term c).form := by
    ext v
    exact ((assignedMask B.2.2).term c).realValue v
  rw [responseCalibration_selectedWeight_form]
  have h : ∀ (t : ℝ) (A : TrialTaylorForm 3),
      trialConjugateForm (t • A) = t • trialConjugateForm A := by
    intro t A
    ext v
    simp only [trialConjugateForm_apply, smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
  rw [h]
  let T : TrialTaylorForm 3 := ((assignedMask B.2.2).term c).form
  change _ • trialConjugateForm (trialSignatureProject (List.finRange 3) e.val.1 T) =
    _ • trialSignatureProject (List.finRange 3) (fun i => !e.val.1 i) T
  rw [conjugate_signature T (List.finRange 3) e.val.1, show trialConjugateForm T = T from hr]

/-- The exact scalar of the paired sum in a complete signature. -/
def responseCalibrationPairedWeight (c : Constants) {j : ℕ} (B : Assignment j)
    (ε : Fin 3 → Bool) : ℝ :=
  ((terms c B).attach.map fun e =>
    (if ε = e.val.1 then responseCalibrationSelectedWeight c B e else 0) +
    (if ε = (fun i => !e.val.1 i) then responseCalibrationSelectedWeight c B e else 0)).sum

theorem responseCalibration_pairedWeight_reconstruct (c : Constants) {j : ℕ}
    (B : Assignment j) (ε : Fin 3 → Bool) :
    installedSignatureForm c B ε =
      responseCalibrationPairedWeight c B ε • installedSignatureForm c B ε := by
  let A := installedSignatureForm c B ε
  let ls := (terms c B).attach
  have h := installedPairedSignature_sum c B ε
  rw [← List.attach_map_val] at h
  change A = (ls.map fun e =>
    (if ε = e.val.1 then e.val.2 else 0) +
    (if ε = (fun t => !e.val.1 t) then trialConjugateForm e.val.2 else 0)).sum at h
  refine h.trans ?_
  let w (e : {e // e ∈ terms c B}) :=
    (if ε = e.val.1 then responseCalibrationSelectedWeight c B e else 0) +
    (if ε = (fun i => !e.val.1 i) then responseCalibrationSelectedWeight c B e else 0)
  have he (e : {e // e ∈ terms c B}) :
      (if ε = e.val.1 then e.val.2 else 0) +
        (if ε = (fun t => !e.val.1 t) then trialConjugateForm e.val.2 else 0) = w e • A := by
    rw [selectedWeight_conjugate c B e, responseCalibration_selectedWeight_form c B e]
    change _ = ((if ε = e.val.1 then responseCalibrationSelectedWeight c B e else 0) +
      (if ε = (fun i => !e.val.1 i) then responseCalibrationSelectedWeight c B e else 0)) • A
    rw [show ∀ x y : ℝ, (x+y) • A = x • A + y • A from fun x y => add_smul x y A]
    congr 1
    · split <;> rename_i ht
      · simp only [ht, A]
      · exact (zero_smul ℝ A).symm
    · split <;> rename_i ht
      · simp only [ht, A]
      · exact (zero_smul ℝ A).symm
  simp_rw [he]
  change (ls.map fun e => w e • A).sum = (ls.map w).sum • A
  induction ls with
  | nil => exact (zero_smul ℝ A).symm
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (add_smul (w e) (l.map w).sum A).symm

theorem responseCalibration_pairedWeight_exact (c : Constants) {j : ℕ}
    (B : Assignment j) (ε : Fin 3 → Bool) :
    responseCalibrationPairedWeight c B ε =
      if installedSignatureForm c B ε = 0 then 0 else 1 := by
  by_cases h : installedSignatureForm c B ε = 0
  · rw [ite_eq_left h, responseCalibrationPairedWeight]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    have hZero : ∀ e : {e // e ∈ terms c B},
      e.val.2 = 0 → responseCalibrationSelectedWeight c B e = 0 := by
      intro e he
      simp [responseCalibrationSelectedWeight, he]
    have hLeft : (if ε = e.val.1 then responseCalibrationSelectedWeight c B e else 0) = 0 := by
      split
      · rename_i he
        have h' := responseCalibration_selectedWeight_form c B e
        rw [← he, h] at h'
        exact hZero e (h'.trans (smul_zero (A := TrialTaylorForm 3) (responseCalibrationSelectedWeight c B e)))
      · rfl
    have hRight : (if ε = (fun i => !e.val.1 i) then responseCalibrationSelectedWeight c B e else 0) = 0 := by
      split
      · rename_i he
        have h' := selectedWeight_conjugate c B e
        rw [← he, h] at h'
        have h'' := h'.trans (smul_zero (A := TrialTaylorForm 3) (responseCalibrationSelectedWeight c B e))
        apply hZero e
        ext v
        have hv := congrArg (fun A : TrialTaylorForm 3 => A v) h''
        simpa only [trialConjugateForm_apply, zero_apply,
          map_eq_zero] using hv
      · rfl
    rw [hLeft, hRight, add_zero]
  · rw [ite_eq_right h]
    apply (smul_left_injective ℝ h)
    change responseCalibrationPairedWeight c B ε • installedSignatureForm c B ε =
      (1 : ℝ) • installedSignatureForm c B ε
    rw [one_smul]
    exact (responseCalibration_pairedWeight_reconstruct c B ε).symm

/-- The two conjugate contributions spend at most one scalar unit per
signature. The original selected list therefore spends at most four. -/
theorem responseCalibration_selectedWeight_sum_le (c : Constants) {j : ℕ} (B : Assignment j) :
    ((terms c B).attach.map (responseCalibrationSelectedWeight c B)).sum ≤ 4 := by
  let w := responseCalibrationSelectedWeight c B
  let p (ε : Fin 3 → Bool) (e : {e // e ∈ terms c B}) :=
    (if ε = e.val.1 then w e else 0) + (if ε = (fun i => !e.val.1 i) then w e else 0)
  have hOcc (l : List {e // e ∈ terms c B}) :
      (∑ ε : Fin 3 → Bool, (l.map (p ε)).sum) = 2 * (l.map w).sum := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]
      have he : ∑ ε : Fin 3 → Bool, p ε e = w e + w e := by
        simp only [p, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [he]
      ring
  have h : (∑ ε : Fin 3 → Bool, responseCalibrationPairedWeight c B ε) ≤ 8 := by
    calc
      _ ≤ ∑ _ : Fin 3 → Bool, (1 : ℝ) := Finset.sum_le_sum fun ε _ => by
        rw [responseCalibration_pairedWeight_exact]
        split <;> norm_num
      _ = _ := by simp
  change (∑ ε : Fin 3 → Bool, ((terms c B).attach.map (p ε)).sum) ≤ 8 at h
  rw [hOcc] at h
  linarith

end QG.Scalar.Scattering.ParticleCalibration
