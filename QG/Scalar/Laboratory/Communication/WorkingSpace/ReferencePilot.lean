import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisBudget

/-! Finite real pulse labels preserve every reference approximation rate. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private reference_norm_add_le from QG.Scalar.Laboratory.Communication.WorkingSpace.ReferenceCorrection

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

private theorem weightAmp_real_sum (w : Space3 → ℝ) (a : ι → ℝ) (f : ι → Amp) :
    weightAmp w (∑ i, a i • f i) = ∑ i, a i • weightAmp w (f i) := by
  funext k b
  simp only [weightAmp, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype ι] in
private theorem reference_real_sum (s : Finset ι) (a : ι → ℝ) (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    Amplitude (∑ i ∈ s, a i • f i) ∧
      normAmp (∑ i ∈ s, a i • f i) ≤ ∑ i ∈ s, |a i| * normAmp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zero_amplitude, by simp [normAmp, pairAmp]⟩
  | insert i s hi ih =>
    have ha := amplitude_smul (a i : ℂ) (hf i)
    have hiA : Amplitude (a i • f i) := Complex.coe_smul (a i) (f i) ▸ ha
    have hiN : normAmp (a i • f i) = |a i| * normAmp (f i) := by
      rw [← Complex.coe_smul, ← ampLp_norm ha, ampLp_smul _ (hf i), norm_smul,
        Complex.norm_real, Real.norm_eq_abs, ampLp_norm (hf i)]
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨amplitude_add hiA ih.1, (reference_norm_add_le hiA ih.1).trans
      (add_le_add hiN.le ih.2)⟩

private theorem real_sum_weighted (a : ι → ℝ) (f : ι → Amp)
    (hf : ∀ i, WeightedLabel (f i)) : WeightedLabel (∑ i, a i • f i) := by
  intro m
  rw [weightAmp_real_sum]
  exact (reference_real_sum Finset.univ a _ (fun i => hf i m)).1

/-- A fixed finite real synthesis preserves validity and every weighted
inverse-power error of the reference amplitudes. -/
theorem ReferenceLabel.real_sum (a : ι → ℝ) {f : ℕ → ι → Amp} {g : ι → Amp}
    (h : ∀ i, ReferenceLabel (fun j => f j i) (g i)) :
    ReferenceLabel (fun j => ∑ i, a i • f j i) (∑ i, a i • g i) := by
  refine ⟨(reference_real_sum Finset.univ a g (fun i => (h i).1)).1,
    real_sum_weighted a g (fun i => (h i).2.1), ?_⟩
  intro m N
  let C : ℝ := ∑ i, |a i|
  have hS : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_all.mpr (fun i => (h i).2.2 m (N+1)),
    hS.eventually_ge_atTop 1, hS.eventually_ge_atTop C] with j hj hL hC
  refine ⟨(reference_real_sum Finset.univ a (f j) (fun i => (hj i).1)).1,
    real_sum_weighted a (f j) (fun i => (hj i).2.1), ?_⟩
  have hSub : (∑ i, a i • f j i) - (∑ i, a i • g i) = ∑ i, a i • (f j i - g i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  have hW (i : ι) : Amplitude (weightAmp (labelWeight m) (f j i - g i)) := by
    rw [weightAmp_sub]
    exact amplitude_sub ((hj i).2.1 m) ((h i).2.1 m)
  rw [hSub, weightAmp_real_sum, zpow_neg, zpow_natCast]
  refine (reference_real_sum Finset.univ a _ hW).2.trans ?_
  calc
    _ ≤ ∑ i, |a i| * ((physicalS j)^(N+1))⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (by simpa only [zpow_neg, zpow_natCast] using (hj i).2.2) (abs_nonneg _)
    _ = C * ((physicalS j)^(N+1))⁻¹ := by rw [← Finset.sum_mul]
    _ ≤ _ := reference_absorb_decay hL hC N

/-- Dilation commutes exactly with the same finite real synthesis. -/
theorem dilate_real_sum (L : ℝ) (a : ι → ℝ) (f : ι → Amp) :
    dilate L (∑ i, a i • f i) = ∑ i, a i • dilate L (f i) := by
  funext k b
  simp only [dilate, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end QG.Scalar.Measurements.Laboratory
