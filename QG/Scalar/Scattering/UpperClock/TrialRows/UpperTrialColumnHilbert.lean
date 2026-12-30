import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedContinuity
import Mathlib.MeasureTheory.Function.L2Space

/-! Strongly continuous Hilbert-space columns on the screened annulus. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- The component of the screened position-window column as a genuine
vector in the unscaled Lebesgue energy space. -/
def trialLocalizedLpColumn (a d : Component) (k : Space3) :
    Lp ℂ 2 (volume : Measure Space3) :=
  (trialLocalizedColumn_memLp hg hθm hθ'm hθ hθ' hS d a k).toLp _

theorem trialLocalizedLpColumn_ae_eq (a d : Component) (k : Space3) :
    trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k =ᵐ[volume]
      fun p => trialLocalizedColumn g θ θ' a d p k :=
  (trialLocalizedColumn_memLp hg hθm hθ'm hθ hθ' hS d a k).coeFn_toLp

theorem trialLocalizedLpColumn_zero (a d : Component) {k : Space3} (hk : θ k = 0) :
    trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k = 0 := by
  apply Lp.ext
  filter_upwards [trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d k,
    Lp.coeFn_zero (E := ℂ) (μ := (volume : Measure Space3)) (p := 2)] with p hp hz
  rw [hp, hz, trialLocalizedColumn_input_support g θ θ' a d hk]
  rfl

private theorem trialLp_norm_sq (u : Lp ℂ 2 (volume : Measure Space3)) :
    ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h' : (∫ p, ((‖u p‖ ^ 2 : ℝ) : ℂ)) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h
  rw [integral_complex_ofReal] at h'
  exact (Complex.ofReal_injective h').symm

/-- Continuity holds in the Hilbert norm of the output, so a continuous
Taylor form gives a continuous coefficient in the incoming wave vector. -/
theorem trialLocalizedLpColumn_continuous (hgi : Integrable g) (hθc : Continuous θ)
    (a d : Component) :
    Continuous (trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d) := by
  let f k := trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k
  apply continuous_iff_continuousAt.mpr
  intro l
  let D := tsupport θ'
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  let F (k p : Space3) :=
    ‖trialLocalizedColumn g θ θ' a d p k - trialLocalizedColumn g θ θ' a d p l‖^2
  have hD : MeasurableSet D := isClosed_closure.measurableSet
  have hμ : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hFnorm (k : Space3) : ‖f k - f l‖^2 = ∫ p, F k p ∂(volume : Measure Space3).restrict D := by
    rw [trialLp_norm_sq, ← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d k,
      trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d l,
      Lp.coeFn_sub (f k) (f l)] with p hk hl hs
    change f k p = _ at hk
    change f l p = _ at hl
    rw [hs, Pi.sub_apply, hk, hl]
    change F k p = D.indicator (F k) p
    by_cases hp : p ∈ D
    · exact (indicator_of_mem hp _).symm
    · rw [indicator_of_notMem hp]
      have hz : θ' p = 0 := notMem_tsupport_iff_eventuallyEq.mp hp |>.eq_of_nhds
      simp [F, trialLocalizedColumn_output_support g θ θ' a d hz]
  have hBound (k p : Space3) : ‖F k p‖ ≤ (2*C)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have he := (norm_sub_le _ _).trans (add_le_add
      (trialLocalizedColumn_norm_le g hθ hθ' d a p k)
      (trialLocalizedColumn_norm_le g hθ hθ' d a p l))
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact he.trans_eq (by dsimp [C]; ring)
  have hM (k : Space3) : Measurable (F k) :=
    (((trialLocalizedColumn_measurable hg hθm hθ'm a d).comp
      (measurable_id.prodMk (measurable_const (a := k)))).sub
      ((trialLocalizedColumn_measurable hg hθm hθ'm a d).comp
        (measurable_id.prodMk (measurable_const (a := l))))).norm.pow_const 2
  have hcont : Continuous (fun k => ∫ p, F k p ∂(volume : Measure Space3).restrict D) :=
    continuous_of_dominated (fun k => (hM k).aestronglyMeasurable)
      (fun k => Eventually.of_forall (hBound k)) (integrable_const _) <|
        Eventually.of_forall fun p => ((trialLocalizedColumn_continuous hg hgi hθc θ' a d p).sub
          continuous_const).norm.pow 2
  have hzero : (∫ p, F l p ∂(volume : Measure Space3).restrict D) = 0 := by simp [F]
  have ht : Tendsto (fun k => ‖f k - f l‖ ^ 2) (𝓝 l) (𝓝 0) := by
    simp_rw [hFnorm]
    rw [← hzero]
    exact hcont.continuousAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ha := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at ha
  exact ha.congr (fun k => by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]; rfl)

end QG.Scalar.Scattering
