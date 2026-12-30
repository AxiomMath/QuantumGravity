import QG.Scalar.Laboratory.Resets.PathResetFrame
import QG.Scalar.Laboratory.Resets.ResetWhiteSpan
import QG.Boson.LabelBounds

/-! A finite white frame for the frozen reset with the original label weights. -/

noncomputable section

open Filter MeasureTheory Set Submodule InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson

private theorem resetAmplitude_congr {f g : Amp} (hf : Amplitude f)
    (he : f =ᵐ[volume] g) : Amplitude g := by
  refine ⟨fun i => (hf.1 i).ae_eq (he.mono fun k hk => congrFun hk i), ?_⟩
  filter_upwards [hf.2, he] with k hk heq
  exact heq ▸ hk

private theorem resetWeight_congr {f g : Amp} (w : Space3 → ℝ) (h : f =ᵐ[volume] g) :
    weightAmp w f =ᵐ[volume] weightAmp w g := by
  filter_upwards [h] with k hk
  rw [weightAmp, weightAmp, hk]

private theorem resetWeight_smul (f : Amp) (w : Space3 → ℝ) (z : ℂ) :
    weightAmp w (z • f) = z • weightAmp w f := by
  funext k a
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
  ring

private theorem resetWeight_shift (f : Amp) (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k) :
    weightAmp w (shiftAmp f) = shiftAmp (weightAmp w f) := by
  have hr : weightAmp w (rotateScalar f) = rotateScalar (weightAmp w f) := by
    funext k a
    by_cases ha : a = sc
    · simp only [weightAmp, rotateScalar, signAmp, undoScalar, ha, ite_true,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [weightAmp, rotateScalar, signAmp, undoScalar, ha, ite_false,
        Pi.smul_apply, smul_eq_mul]
  have hm (g : Amp) : weightAmp w (realMate g) = realMate (weightAmp w g) := by
    funext k a
    change (w k : ℂ) * conj (g (-k) a) = conj ((w (-k) : ℂ) * g (-k) a)
    rw [map_mul, Complex.conj_ofReal, hw]
  simp only [shiftAmp, resetWeight_smul, weightAmp_sub, hm, hr]

private theorem resetWeight_add (f g : Amp) (w : Space3 → ℝ) :
    weightAmp w (f + g) = weightAmp w f + weightAmp w g := by
  funext k
  exact smul_add _ _ _

private def resetWhiteWeighted : Submodule ℝ realFrameSpace where
  carrier := {u | ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) (frameRep u))}
  zero_mem' m := by
    apply resetAmplitude_congr _ ((resetWeight_congr (labelWeight m) realFrame_rep_zero).symm)
    have hz : weightAmp (labelWeight m) (0 : Amp) = 0 := by
      funext k i
      simp [weightAmp]
    exact hz.symm ▸ zero_amplitude
  add_mem' {u v} hu hv m := by
    have h := resetWeight_congr (labelWeight m) (frameRep_add u v)
    rw [resetWeight_add] at h
    exact resetAmplitude_congr (amplitude_add (hu m) (hv m)) h.symm
  smul_mem' t u hu m := by
    have h := resetWeight_congr (labelWeight m) (frameRep_smul (t : ℂ) u)
    rw [resetWeight_smul] at h
    exact resetAmplitude_congr (amplitude_smul _ (hu m)) h.symm

private theorem resetShift_mem_weighted {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    shift f ∈ resetWhiteWeighted := by
  intro m
  have h := resetWeight_congr (labelWeight m) (shift_rep hf)
  rw [resetWeight_shift f _ (fun k => by simp [labelWeight])] at h
  exact resetAmplitude_congr (shift_real (hw m)).1 h.symm

private theorem resetMomentum_mem_weighted {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    resetMomentum f ∈ resetWhiteWeighted := by
  apply resetWhiteWeighted.smul_mem
  refine resetShift_mem_weighted (amplitude_smul _ hf) (fun m => ?_)
  rw [resetWeight_smul]
  exact amplitude_smul _ (hw m)

/-- A single prefix contains the actual reset translations, their momentum
components and the load partners. Every mode in that prefix has the
original polynomial and infrared label weights in momentum Lebesgue
measure, at every fixed order. -/
theorem pathReset_weightedWhiteSpan {c : Constants} {l : Layout} {r : ℝ} (R : Reset l r c) :
    ∃ (b : WhiteBasis) (d : ℕ),
      (∀ i : Paths.Slot,
        let K := span ℝ (b '' Iio d)
        shift (amplitude c.hbar (R.q i)) ∈ K ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ K ∧
        resetMomentum (amplitude c.hbar (legLoad l r i)) ∈ K) ∧
      ∀ i < d, ∀ m, Amplitude (weightAmp (labelWeight m) (Boson.frame b i)) := by
  let u : Paths.Slot ⊕ Paths.Slot ⊕ Paths.Slot → realFrameSpace :=
    Sum.elim (fun i => shift (amplitude c.hbar (R.q i))) <|
      Sum.elim (fun i => resetMomentum (amplitude c.hbar (R.q i)))
        (fun i => resetMomentum (amplitude c.hbar (legLoad l r i)))
  let K := span ℝ (range u)
  have hfin : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite _ (finite_range u)
  have hK : K ≤ resetWhiteWeighted := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i | (i | i)
    · exact resetShift_mem_weighted (amplitude_valid c.quantum (R.q i))
        (fun m => weighted_amplitude_valid m c.quantum (R.q i))
    · exact resetMomentum_mem_weighted (amplitude_valid c.quantum (R.q i))
        (fun m => weighted_amplitude_valid m c.quantum (R.q i))
    · exact resetMomentum_mem_weighted (amplitude_valid c.quantum (legLoad l r i))
        (fun m => weighted_amplitude_valid m c.quantum (legLoad l r i))
  obtain ⟨b, d, hd⟩ := resetWhiteSpan_exact K hfin
  refine ⟨b, d, fun i => ?_, fun i hi => ?_⟩
  · dsimp only
    rw [hd]
    exact ⟨subset_span (mem_range_self (Sum.inl i)),
      subset_span (mem_range_self (Sum.inr (Sum.inl i))),
      subset_span (mem_range_self (Sum.inr (Sum.inr i)))⟩
  · have hm : b i ∈ K := hd ▸ subset_span ⟨i, hi, rfl⟩
    exact hK hm

end QG.Scalar.Laboratory
