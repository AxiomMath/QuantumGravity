import QG.Scalar.Laboratory.Communication.Probes.ListDom
import QG.Scalar.Laboratory.Communication.Probes.ListSmall

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

def moderate (ρ : ℝ) (m : ℕ) : Set (Shell m) :=
  {q | ∀ i, logTail (q i) ≤ 6 * (1 + Real.log ρ) * radialTail (q i)}

theorem moderate_measurable (ρ : ℝ) (m : ℕ) : MeasurableSet (moderate ρ m) := by
  have hLog : Measurable logTail := by
    unfold logTail
    exact (measurable_const.add (Real.measurable_log.comp
      (measurable_const.add (measurable_const.div measurable_norm)))).mul radialTail_measurable
  rw [moderate, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (hLog.comp (measurable_pi_apply i))
    (measurable_const.mul (radialTail_measurable.comp (measurable_pi_apply i)))

theorem moderate_prod {ρ : ℝ} {q : Shell m} (hq : q ∈ moderate ρ m) :
    (∏ i, logTail (q i)) ≤ (6 * (1 + Real.log ρ))^m * ∏ i, radialTail (q i) := by
  calc
    (∏ i, logTail (q i)) ≤ ∏ i, (6 * (1 + Real.log ρ)) * radialTail (q i) :=
      Finset.prod_le_prod₀ (fun i _ => (logTail_pos (q i)).le) (fun i _ => hq i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem small_prod {ρ : ℝ} (hρ : 2 ≤ ρ) {q : Shell m} (hq : q ∉ moderate ρ m) :
    (∏ i, logTail (q i)) ≤ ρ^(-3 : ℤ) * 24^m * ∏ i, weightedTail (q i) := by
  classical
  change ¬ (∀ i, logTail (q i) ≤ 6 * (1 + Real.log ρ) * radialTail (q i)) at hq
  obtain ⟨i, hi⟩ := not_forall.mp hq
  have hWidth : 0 ≤ ρ ^ (-3 : ℤ) := zpow_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans hρ) _
  have hSelected : logTail (q i) ≤ ρ ^ (-3 : ℤ) * (24 * weightedTail (q i)) := by
    calc
      _ ≤ 8 * ρ ^ (-3 : ℤ) * weightedTail (q i) := (logTail_split hρ (q i)).resolve_left hi
      _ = ρ ^ (-3 : ℤ) * (8 * weightedTail (q i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [(weightedTail_pos (q i)).le]) hWidth
  have hOther (j : Fin m) : logTail (q j) ≤ 24 * weightedTail (q j) := by
    have hWeight : 1 ≤ removalWeight (q j) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    exact (le_mul_of_one_le_left (logTail_pos (q j)).le hWeight).trans (removal_logTail (q j))
  calc
    (∏ j, logTail (q j)) = logTail (q i) * ∏ j ∈ Finset.univ.erase i, logTail (q j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ (ρ ^ (-3 : ℤ) * (24 * weightedTail (q i))) *
        (∏ j ∈ Finset.univ.erase i, 24 * weightedTail (q j)) :=
      mul_le_mul hSelected
        (Finset.prod_le_prod₀ (fun j _ => (logTail_pos (q j)).le) (fun j _ => hOther j))
        (Finset.prod_nonneg (fun j _ => (logTail_pos (q j)).le))
        (mul_nonneg hWidth (mul_nonneg (by norm_num) (weightedTail_pos (q i)).le))
    _ = ρ ^ (-3 : ℤ) * (∏ j, 24 * weightedTail (q j)) := by
      rw [mul_assoc]
      exact congrArg (fun z => ρ ^ (-3 : ℤ) * z)
        (Finset.mul_prod_erase Finset.univ (fun j => (24 : ℝ) * weightedTail (q j)) (Finset.mem_univ i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

end QG.Scalar.Measurements.Laboratory
