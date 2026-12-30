import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The capped small-leg charge used by the global colour profiles. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false

/-- Sum the capped frequency square over the legs below the soft cutoff. -/
def newtonColourCharge (c : Constants) (B t : ℝ) : ShellObservable ℝ where
  value n k := ∑ i : Fin n,
    if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then min (frequency c (k i)^2) (t^2) else 0
  measurable n := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have h : Measurable (fun k : Shell n => frequency c (k i)) :=
      measurable_const.mul (measurable_pi_apply i).norm
    exact ((h.pow_const 2).min measurable_const).ite
      (measurableSet_le h measurable_const) measurable_const
  perm n σ k := by
    simpa only [Function.comp_apply] using Equiv.sum_comp σ (fun i =>
      if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then min (frequency c (k i)^2) (t^2) else 0)

theorem newtonColourCharge_isometry (c : Constants) (B t : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (k : Shell n) :
    (newtonColourCharge c B t).value n (R ∘ k) = (newtonColourCharge c B t).value n k := by
  simp only [newtonColourCharge]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hFrequency : frequency c ((R ∘ k) i) = frequency c (k i) :=
    congrArg (fun r : ℝ => c.length * r) (R.norm_map (k i))
  exact if_congr (by rw [hFrequency]) (by rw [hFrequency]) rfl

/-- Each capped square is at most the cap times the leg frequency. -/
theorem newtonColourCharge_bound (c : Constants) (B : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (k : Shell n) :
    0 ≤ (newtonColourCharge c B t).value n k ∧
      (newtonColourCharge c B t).value n k ≤ t * ((freeTotal c.hbar k).1 / c.mass) := by
  simp only [newtonColourCharge, freeTotal_div_mass, sumEnergy, id_eq, Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => ?_
    have hf : 0 ≤ frequency c (k i) :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    split_ifs
    · rcases le_total (frequency c (k i)) t with h | h
      · exact (min_le_left _ _).trans (by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right h hf)
      · exact (min_le_right _ _).trans (by
          simpa only [pow_two] using mul_le_mul_of_nonneg_left h ht)
    · exact mul_nonneg ht hf

end QG.Scalar.Fields
