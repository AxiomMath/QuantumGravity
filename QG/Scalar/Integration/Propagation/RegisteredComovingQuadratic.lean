import QG.Scalar.Integration.Propagation.RegisteredComovingKernel
import QG.Scalar.Integration.Propagation.RegisteredComovingPlane
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountScale

/-! Pullback of the quadratic Wick graph on the original weighted label. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Boson.Removal Fields
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem weightAmp_dilate (L : ℝ) (b : Space3 → ℝ) (f : Amp) :
    weightAmp (fun k => b (L • k)) (dilate L f) = dilate L (weightAmp b f) := by
  funext k j
  simp only [weightAmp, dilate, Pi.smul_apply, smul_eq_mul]
  ring

private theorem weightAmp_real_smul (b : Space3 → ℝ) (t : ℝ) (f : Amp) :
    weightAmp b (t • f) = t • weightAmp b f := by
  funext k j
  simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- A fixed even weight is read on the original label in the pullback of
the physical shift. Its amplitude norm costs at most the norm-two shift. -/
theorem pullback_shift {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    {b : Space3 → ℝ} (he : ∀ k, b (-k) = b k) (hw : Amplitude (weightAmp b f)) :
    let g := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp b g) ∧ normAmp (weightAmp b g) ≤ 2 * normAmp (weightAmp b f) := by
  intro g
  let v := dilate L f
  let b₁ (k : Space3) := b (L • k)
  have hb₁ (k : Space3) : b₁ (-k) = b₁ k := by simpa only [b₁, smul_neg] using he (L • k)
  have hIn : weightAmp b₁ v = dilate L (weightAmp b f) := weightAmp_dilate L b f
  obtain ⟨hg, hG⟩ := weighted_shift_bound b₁ hb₁ (dilate_valid hL hf)
    (hIn.symm ▸ dilate_valid hL hw)
  have hOut : weightAmp b g = dilate L⁻¹ (weightAmp b₁ (frameRep (shift v))) := by
    simpa only [b₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul] using
      weightAmp_dilate L⁻¹ b₁ (frameRep (shift v))
  rw [hIn] at hG
  rw [hOut]
  exact ⟨dilate_valid (inv_pos.mpr hL) hg,
    by simpa only [normAmp, dilate_pair hL, dilate_pair (inv_pos.mpr hL)] using hG⟩

/-- The quadratic part of the actual shear has graph control
with the weighted label measured before macroscopic scaling. -/
theorem quadratic_graphControl {H : Hilbert} {c : Constants} (E : Shear c) (S : Sectors H)
    {A : Spectrum H} (hA : PowerScale S c.hbar A) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ (B : WhiteBasis) {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      ((E.form (shift (dilate L (L • f)))).quadraticPart.pullback (dilationFrame hL)).GraphControl
        S B A
          (fun m => C m * scaleCost L ^ (2*(m+2)) *
            normAmp (weightAmp (labelWeight (2*(m+2))) f)) := by
  obtain ⟨J, hJ, hKernel⟩ := kernel E
  obtain ⟨C, hC, hGraph⟩ := WickForm.graphControl_of_weighted_planes_on_scale c.quantum S hA
  choose P hP hPlane using weighted_plane
  refine ⟨fun m => 2 * C m * P (m+1) * J, fun m => by positivity [hC m, hP (m+1)], ?_⟩
  intro B L hL f hf hw
  obtain ⟨K, hKm, hBound, hScale, hEval⟩ := hKernel hL
  let d := shift (dilate L (L • f))
  let g := dilate L⁻¹ (frameRep d)
  let F (i : Spins 3) := firstLeg (i 0) (K i) g
  let Q := (E.form d).quadraticPart.pullback (dilationFrame hL)
  have hfL : Amplitude (L • f) := by
    change Amplitude ((L : ℂ) • f)
    exact amplitude_smul _ hf
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL) (frameRep_real d).1
  have hWeight (j : ℕ) : Amplitude (weightAmp (labelWeight j) g) ∧
      normAmp (weightAmp (labelWeight j) g) ≤ 2 * (L * normAmp (weightAmp (labelWeight j) f)) := by
    have hW := amplitude_smul (L : ℂ) (hw j)
    have hWL : Amplitude (weightAmp (labelWeight j) (L • f)) := by
      rw [weightAmp_real_smul]
      exact hW
    obtain ⟨hValid, hPrice⟩ := pullback_shift hL hfL (fun k => by simp [labelWeight]) hWL
    refine ⟨hValid, hPrice.trans_eq ?_⟩
    rw [weightAmp_real_smul, normAmp_real_smul _ (hw j), abs_of_pos hL]
  have hCost (m : ℕ) (i : Spins 3) :=
    hPlane (m+1) (scaleCost_one hL) (div_nonneg hJ.le hL.le) (hKm i)
      (hBound i) (hScale i) hg (hWeight (2*(m+1+1))).1 (i 0)
  let D (m : ℕ) := P (m+1) * J * scaleCost L ^ (2*(m+2)) *
    (2 * normAmp (weightAmp (labelWeight (2*(m+2))) f))
  have hD (m : ℕ) : 0 ≤ D m := by
    unfold D
    exact mul_nonneg (mul_nonneg (mul_nonneg (hP _).le hJ.le)
      (pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hSq (m : ℕ) (i : Spins 3) : (∫ p, ‖costPlane (m+1) (F i) p‖^2) ≤ (D m)^2 := by
    refine (hCost m i).2.2.trans (pow_le_pow_left₀ ?_ ?_ 2)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hP _).le (div_nonneg hJ.le hL.le))
        (pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _)) (Real.sqrt_nonneg _)
    · calc
        _ ≤ P (m+1) * (J/L) * scaleCost L ^ (2*(m+2)) *
            (2 * (L * normAmp (weightAmp (labelWeight (2*(m+2))) f))) :=
          mul_le_mul_of_nonneg_left (hWeight _).2
            (mul_nonneg (mul_nonneg (hP _).le (div_nonneg hJ.le hL.le))
              (pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _))
        _ = D m := by
          dsimp only [D]
          rw [div_eq_mul_inv]
          calc
            _ = (L⁻¹ * L) * (P (m+1) * J * scaleCost L ^ (2*(m+2)) *
                (2 * normAmp (weightAmp (labelWeight (2*(m+2))) f))) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hL.ne', one_mul]
  have h := hGraph B Q F D (by simp [Q, WickForm.pullback, WickForm.quadraticPart]) rfl
    hD (hEval d) (fun i => (hCost 0 i).1) (fun m i => (hCost m i).2.1) hSq
  have hEq (m : ℕ) : C m * D m = 2 * C m * P (m+1) * J * scaleCost L ^ (2*(m+2)) *
      normAmp (weightAmp (labelWeight (2*(m+2))) f) := by unfold D; ring
  simpa only [hEq] using h

end QG.Scalar.Integration.RegisteredQuiet
