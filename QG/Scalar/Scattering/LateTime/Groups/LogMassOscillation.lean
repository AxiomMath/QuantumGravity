import QG.Scalar.Scattering.LateTime.Groups.LogMassMeasure
import QG.Scalar.Scattering.Shifts.Shift

/-! Fourier decay for the exact free total-energy phase acting on integrable
log-mass columns. The change of variables includes the physical Jacobian. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology FourierTransform
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

def energyJacobian (ϑ : Cutoff) (v : Space3) (y : ℝ) : ℝ :=
  massAt ϑ y ^ 2 / (momentumAt ϑ v y).1

theorem energyJacobian_pos (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    0 < energyJacobian ϑ v y :=
  div_pos (sq_pos_of_pos (massAt_pos ϑ y))
    ((norm_nonneg v).trans_lt (momentumAt_future ϑ v y))

/-- The pushed-forward column on the energy line, extended by zero below
the timelike threshold. -/
def energyColumn (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi ‖v‖).indicator fun E =>
    let y := logCoordinate ϑ (E, v)
    ((energyJacobian ϑ v y : ℂ)⁻¹) * f y

private theorem energyColumn_comp (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) (y : ℝ) :
    energyColumn ϑ v f (momentumAt ϑ v y).1 =
      ((energyJacobian ϑ v y : ℂ)⁻¹) * f y := by
  unfold energyColumn
  rw [indicator_of_mem (show (momentumAt ϑ v y).1 ∈ Ioi ‖v‖ from momentumAt_future ϑ v y)]
  change ((energyJacobian ϑ v (logCoordinate ϑ (momentumAt ϑ v y)) : ℂ)⁻¹) *
    f (logCoordinate ϑ (momentumAt ϑ v y)) = _
  rw [logCoordinate_momentumAt]

theorem integrable_energyColumn (ϑ : Cutoff) (v : Space3) {f : ℝ → ℂ}
    (hf : Integrable f) : Integrable (energyColumn ϑ v f) := by
  unfold energyColumn
  rw [integrable_indicator_iff measurableSet_Ioi, ← range_momentumAt_energy ϑ v, ← image_univ]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ => (hasDerivAt_momentumAt_energy ϑ v y).hasDerivWithinAt)
    (momentumAt_energy_injective ϑ v).injOn _).mpr
  rw [IntegrableOn, Measure.restrict_univ]
  refine hf.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [show ((momentumAt ϑ v y).1, v) = momentumAt ϑ v y from rfl, logCoordinate_momentumAt]
  change f y = |energyJacobian ϑ v y| • (((energyJacobian ϑ v y : ℂ)⁻¹) * f y)
  rw [abs_of_pos (energyJacobian_pos ϑ v y), Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (energyJacobian_pos ϑ v y).ne'), one_mul]

theorem integral_energyColumn (ϑ : Cutoff) (v : Space3) (f g : ℝ → ℂ) :
    (∫ E, g E * energyColumn ϑ v f E) =
      ∫ y, g (momentumAt ϑ v y).1 * f y := by
  let Φ (E : ℝ) := g E * energyColumn ϑ v f E
  have hΦ : (Ioi ‖v‖).indicator Φ = Φ := by
    ext E
    by_cases hE : E ∈ Ioi ‖v‖
    · exact indicator_of_mem hE Φ
    · rw [indicator_of_notMem hE]
      change 0 = g E * energyColumn ϑ v f E
      rw [energyColumn, indicator_of_notMem hE, mul_zero]
  change (∫ E, Φ E) = _
  calc
    _ = ∫ E in Ioi ‖v‖, Φ E := by rw [← integral_indicator measurableSet_Ioi, hΦ]
    _ = ∫ y, |energyJacobian ϑ v y| • Φ (momentumAt ϑ v y).1 := by
      rw [← range_momentumAt_energy ϑ v, ← image_univ,
        integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun y _ => (hasDerivAt_momentumAt_energy ϑ v y).hasDerivWithinAt)
          (momentumAt_energy_injective ϑ v).injOn, Measure.restrict_univ]
      rfl
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [Φ]
      rw [energyColumn_comp, abs_of_pos (energyJacobian_pos ϑ v y), Complex.real_smul]
      rw [show (energyJacobian ϑ v y : ℂ) *
        (g (momentumAt ϑ v y).1 * ((energyJacobian ϑ v y : ℂ)⁻¹ * f y)) =
          (g (momentumAt ϑ v y).1 * f y) *
            ((energyJacobian ϑ v y : ℂ) * (energyJacobian ϑ v y : ℂ)⁻¹) by ring,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (energyJacobian_pos ϑ v y).ne'), mul_one]

/-- The regular (absolutely integrable) radial contribution vanishes in both
signed time directions for the canonical energy dispersion. -/
theorem tendsto_logMass_oscillation (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) :
    Tendsto (fun s : ℝ => ∫ y, cis (s * (momentumAt ϑ v y).1) * f y)
      (cocompact ℝ) (𝓝 0) := by
  have hc : 0 < 2 * Real.pi := by positivity
  have hscale : Tendsto (fun s : ℝ => -s / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun s : ℝ => ‖-s / (2 * Real.pi)‖) (cocompact ℝ) atTop
    simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hc]
    have hn : Tendsto (fun s : ℝ => ‖s‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    exact (show Tendsto (fun s : ℝ => |s|) (cocompact ℝ) atTop by simpa using hn).atTop_div_const hc
  refine ((Real.zero_at_infty_fourier (energyColumn ϑ v f)).comp hscale).congr' ?_
  refine Eventually.of_forall fun s => ?_
  dsimp only [Function.comp_apply]
  rw [← integral_energyColumn ϑ v f (fun E => cis (s * E))]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  have he : -2 * Real.pi * E * (-s / (2 * Real.pi)) = s * E := by
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [he, cis, mul_comm Complex.I, smul_eq_mul]

end QG.Scalar.Scattering
