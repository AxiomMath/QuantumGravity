import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleProjection

/-! The selected visible blocks diagonalize the middle compression. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_sum)
open private outerVisibleCarrierObservable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

set_option autoImplicit false

/-- Commutation with the active visible-energy cuts kills the cross terms
between distinct selected carriers in the middle compression. -/
theorem newton_colour_diagonal (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (T : Op completedHilbert) (hFirst : visible + 7 ≤ j)
    (hSelect : ∀ v : completedHilbert.E,
      let w := middle c visible stage j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4), outerVisibleCarrierProjection completedSectors c visible i stage w = w)
    (hT : ∀ i ∈ Finset.Icc (j - 7) (j + 4),
      Commute T (((rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹).spectral completedSectors).P (Ici (r i)))) :
    let M := middle c visible stage j
    let P (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
    M * T * M = M * (∑ i ∈ Finset.Icc (j - 7) (j + 4), P i * T * P i) * M := by
  intro M P
  let I := Finset.Icc (j - 7) (j + 4)
  let V (i : ℕ) := rareReturn_outerVisibleObservable c (r i ^ 4)⁻¹
  let E (i : ℕ) := ((V i).spectral completedSectors).P (Ici (r i))
  have hWave (i l n : ℕ) (v : completedHilbert.E) :
      ∀ᵐ k ∂volume, completedSectors.wave n ((P i * E l) v) k =
        if outerVisibleCarrier c visible i stage k ∧ r l ≤ (V l).value n k then
          completedSectors.wave n v k else 0 := by
    filter_upwards [visible_wave c visible i stage n (E l v),
      (V l).spectral_event completedSectors (Ici (r l)) measurableSet_Ici n v] with k hP hE
    change completedSectors.wave n (P i (E l v)) k = _
    rw [hP, hE]
    by_cases hi : outerVisibleCarrier c visible i stage k <;>
      simp only [hi, Set.mem_Ici, true_and, false_and, ite_false, ite_true]
  have hComm (i l : ℕ) : Commute (P i) (E l) :=
    shell_commute completedSectors (outerVisibleCarrierObservable c visible i stage) (V l)
      (measurableSet_singleton 1) measurableSet_Ici
  have hUpper (l : ℕ) : P l * E l = P l := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [hWave l l n v, visible_wave c visible l stage n v] with k hPE hP
    rw [hPE, hP]
    by_cases hl : outerVisibleCarrier c visible l stage k
    · have hGate : r l ≤ (V l).value n k := hl.1.1.2
      simp only [hl, hGate, and_self, ite_true]
    · simp only [hl, false_and, ite_false]
  have hLower {i l : ℕ} (hl : l ∈ I) (hil : i < l) : P i * E l = 0 := by
    have hLo := (Finset.mem_Icc.mp hl).1
    have hVisible : visible ≤ l := by omega
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [hWave i l n v, wave_zero completedSectors n] with k hPE hZero
    change completedSectors.wave n ((P i * E l) v) k = completedSectors.wave n 0 k
    change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hZero
    have hOutside : ¬ (outerVisibleCarrier c visible i stage k ∧ r l ≤ (V l).value n k) :=
      fun ⟨hi, hGate⟩ => hi.1.2 l hil ⟨hVisible, hGate⟩
    rw [hPE, hZero, ite_eq_right hOutside]
  have hCross {i l : ℕ} (hl : l ∈ I) (hil : i < l) :
      P i * T * P l = 0 ∧ P l * T * P i = 0 := by
    have hUpper' : E l * P l = P l := (hComm l l).eq.symm.trans (hUpper l)
    have hLower' : E l * P i = 0 := (hComm i l).eq.symm.trans (hLower hl hil)
    have hTE : T * E l = E l * T := (hT l hl).eq
    constructor
    · calc
        P i * T * P l = (P i * T) * (E l * P l) := by rw [hUpper']
        _ = (P i * E l) * T * P l := by
          simpa only [mul_assoc] using congrArg (fun X : Op completedHilbert => P i * X * P l) hTE
        _ = 0 := by rw [hLower hl hil, zero_mul, zero_mul]
    · calc
        P l * T * P i = (P l * E l) * T * P i := by rw [hUpper]
        _ = (P l * T) * (E l * P i) := by
          simpa only [mul_assoc] using congrArg (fun X : Op completedHilbert => P l * X * P i) hTE.symm
        _ = 0 := by rw [hLower', mul_zero]
  have hOff {i l : ℕ} (hi : i ∈ I) (hl : l ∈ I) (hne : i ≠ l) : P i * T * P l = 0 := by
    rcases lt_or_gt_of_ne hne with hil | hli
    · exact (hCross hl hil).1
    · exact (hCross hi hli).2
  let Q := ∑ i ∈ I, P i
  have hDiag : Q * T * Q = ∑ i ∈ I, P i * T * P i := by
    simp only [Q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    exact fun l hl hli => hOff hi hl hli.symm
  obtain ⟨hQM, hMQ⟩ := middle_sum c visible stage j hSelect
  change Q * M = M at hQM
  change M * Q = M at hMQ
  change M * T * M = M * (∑ i ∈ I, P i * T * P i) * M
  calc
    _ = (M * Q) * T * (Q * M) := by rw [hMQ, hQM]
    _ = M * (Q * T * Q) * M := by simp only [mul_assoc]
    _ = _ := by rw [hDiag]

end QG.Scalar.Fields
