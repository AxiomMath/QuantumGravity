import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedColumnL2

/-! Continuous dependence of each localized column on the incoming wave vector. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private measurable_cis_delay norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

theorem trialWindowKernel_continuous {g : Space3 → ℝ} (hg : Measurable g) (hi : Integrable g)
    (p : Space3) :
    Continuous (fun k : Space3 => trialWindowKernel g 0 p k) := by
  simp only [trialWindowKernel, sub_zero]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun y : Space3 => ‖g y‖) ?_ ?_ hi.norm ?_)
  · intro k
    exact ((Complex.continuous_ofReal.measurable.comp hg).mul
      (measurable_cis_delay (by fun_prop))).aestronglyMeasurable
  · intro k
    exact Eventually.of_forall fun y => by
      rw [norm_mul, norm_cis_delay, mul_one, Complex.norm_real]
  · exact Eventually.of_forall fun y => continuous_const.mul (by
      unfold cis
      fun_prop)

theorem trialLocalizedColumn_continuous {g θ : Space3 → ℝ} (hg : Measurable g)
    (hgi : Integrable g) (hθ : Continuous θ) (θ' : Space3 → ℝ)
    (a d : Component) (p : Space3) :
    Continuous (fun k : Space3 => trialLocalizedColumn g θ θ' a d p k) := by
  unfold trialLocalizedColumn
  exact continuous_const.mul
    ((trialWindowKernel_continuous hg hgi p).mul (Complex.continuous_ofReal.comp hθ))

end QG.Scalar.Scattering
