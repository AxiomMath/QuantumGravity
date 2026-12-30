import QG.Scalar.Laboratory.Communication.Probes.SignedLists

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m : ℕ} (R : Smoothing) (a : Fin m → Bool) {ρ : ℝ}

theorem signedAverage_measurable {F : Shell m → ℂ} (hF : Measurable F)
    (hρ : 0 < ρ) (r : Space3) :
    Measurable (signedAverage R a F ρ r) := by
  have hFrequency : Measurable (signedFrequency a) :=
    Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul (measurable_pi_apply i).norm
  have hVector : Measurable (signedVector a) :=
    Finset.measurable_sum Finset.univ fun i _ =>
      ((reflectLeg (a i)).measurable.comp (measurable_pi_apply i)).neg
  exact (((labSplitTimeFactor_continuous R hρ).measurable.comp hFrequency).mul
    ((labSplitCenterFactor_continuous R ρ r).measurable.comp hVector)).mul hF

theorem signedAverage_tendsto {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ}
    (h : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q))) (ρ : ℝ) (r : Space3) (q : Shell m) :
    Tendsto (fun n => signedAverage R a (F n) ρ r q) atTop
      (𝓝 (signedAverage R a L ρ r q)) := by
  exact tendsto_const_nhds.mul (h q)

theorem signedAverage_le (F : Shell m → ℂ) (hρ : 0 < ρ) (r : Space3) (q : Shell m) :
    ‖signedAverage R a F ρ r q‖ ≤ ‖F q‖ := by
  rw [signedAverage, norm_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (labSplitCenterFactor_norm R ρ r (signedVector a q))).trans
    (labSplitTimeFactor_norm_le_one R hρ (signedFrequency a q))

end QG.Scalar.Measurements.Laboratory
