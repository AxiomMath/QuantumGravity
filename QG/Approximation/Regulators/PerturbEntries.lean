import QG.Approximation.Regulators.WeightRange

/-! Perturb the matrix before quantifying over the realization. The starting weight may be either a fitted weight or a pure power of 1+N. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {n w w' j u : ℕ} {c C c' C' μ : ℝ} {T V : Entries n}
    {d : Occupation n → ℝ}

def perturbEntries (T V : Entries n) (μ : ℝ) := T + (μ:ℂ) • V

theorem translate_perturbEntries (T V : Entries n) (μ a : ℝ) :
    translateEntries (perturbEntries T V μ) a = perturbEntries (translateEntries T a) V μ := by
  rw [perturbEntries,perturbEntries,translateEntries,translateEntries,add_right_comm]

theorem perturb_form (T V : Entries n) (μ : ℝ) (s : Finset (Occupation n)) (f : Occupation n → ℂ) :
    (finiteMatrixForm s (perturbEntries T V μ) f f).re =
      (finiteMatrixForm s T f f).re + μ * (finiteMatrixForm s V f f).re := by
  rw [show finiteMatrixForm s (perturbEntries T V μ) f f =
      finiteMatrixForm s T f f + (μ:ℂ) * finiteMatrixForm s V f f by
    simp only [finiteMatrixForm,perturbEntries,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,add_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
    Complex.add_re,Complex.re_ofReal_mul]

theorem WeightedOrder.perturb (h : WeightedOrder w c C d T)
    (he : WeightedOrder w' c' C' (occupationPower n j) V)
    (hd : ∀ i, shiftLevel i ≤ d i) (hm : 0 ≤ μ) :
    WeightedOrder (max w w') (min c c') (max C C') (perturbedWeight d j μ)
      (perturbEntries T V μ) := by
  constructor
  · intro i l hil
    by_cases ht : T i l = 0
    · refine (he.width i l ?_).mono (le_max_right _ _)
      intro hv
      exact hil (by simp [perturbEntries,ht,hv])
    exact (h.width i l ht).mono (le_max_left _ _)
  · intro i l
    have hl := (shiftLevel_pos l).le.trans (hd l)
    simp only [perturbEntries,Pi.add_apply,Pi.smul_apply,smul_eq_mul,perturbedWeight,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ((h.entry i l).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)) ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm,mul_left_comm (max C C')]
    exact mul_le_mul_of_nonneg_left ((he.entry i l).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg (shiftLevel_pos _).le _))) hm
  intro s f
  rw [perturb_form]
  simp only [perturbedWeight,add_mul,Finset.sum_add_distrib,mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Finset.sum_nonneg fun i _ => mul_nonneg ((shiftLevel_pos i).le.trans (hd i))
      (sq_nonneg _))).trans (h.floor s f)) ?_
  simp only [mul_assoc μ]
  rw [← Finset.mul_sum,mul_left_comm (min c c')]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (shiftLevel_pos i).le _)
      (sq_nonneg _))).trans (he.floor s f)) hm

theorem WeightedOrder.perturb_difference (he : WeightedOrder w' c' C' (occupationPower n j) V)
    (T : Entries n) (hw : w' ≤ w) (hu : j ≤ u) (hC : 0 ≤ C') (hm : 0 ≤ μ) :
    EntryOrder w u (μ*C') (perturbEntries T V μ - T) := by
  rw [perturbEntries,add_sub_cancel_left]
  refine ⟨mul_nonneg hm hC,fun i l hil => (he.width i l ?_).mono hw,fun i l => ?_⟩
  · exact fun h => hil (by simp [h])
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((he.entry i l).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (shiftLevel_one _) hu) hC)) hm

end QG.Approximation
