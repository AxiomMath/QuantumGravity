import QG.Scalar.Scattering.PhaseSpace.PairDisintegration
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! The invariant two-body spectral measure as the image of Lebesgue total
momentum and the canonical rest-sphere fibre measure. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

local instance pairSpectralMeasureFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

def futureCone : Set Four := {P | ‖P.2‖ < P.1}

theorem isOpen_futureCone : IsOpen futureCone :=
  isOpen_lt continuous_snd.norm continuous_fst

theorem measurable_boostedRestPair :
    Measurable (fun z : Four × Angle => boostedRestPair z.1 z.2) := by
  rw [measurable_pi_iff]
  intro i
  fin_cases i <;> unfold boostedRestPair boostTo nullVec opposite invariantMass minkowski <;> fun_prop

theorem lintegral_pair_timelike_rest {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in pairTimelike, ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) * F p) =
      ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, ∫⁻ n : Angle,
        F (boostedRestPair (E, v) n) ∂phaseTwo ∂volume ∂volume := by
  rw [lintegral_pair_timelike hF]
  refine lintegral_congr (μ := (volume : Measure Space3)) fun v => ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := ‖v‖))] with E hE
  exact lintegral_pairAtTotal_eq_boostedRestPair (E, v) hE hF

private theorem lintegral_futureCone {f : Four → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ P in futureCone, f P) =
      ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, f (E, v) ∂volume ∂volume := by
  rw [← lintegral_indicator isOpen_futureCone.measurableSet, Measure.volume_eq_prod,
    lintegral_prod_symm' _ (hf.indicator isOpen_futureCone.measurableSet)]
  refine lintegral_congr (μ := (volume : Measure Space3)) fun v => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr (μ := (volume : Measure ℝ)) fun E => ?_
  rfl

private theorem measurable_pairSpectralWeight :
    Measurable (fun p : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p)) := by
  unfold onShell legMeasure
  fun_prop

def pairSpectral : Measure (Shell 2) :=
  ((volume : Measure (Shell 2)).restrict pairTimelike).withDensity
    (fun p => ENNReal.ofReal ((2 * Real.pi)^4 * onShell p))

theorem pairSpectral_eq_map :
    pairSpectral = Measure.map (fun z : Four × Angle => boostedRestPair z.1 z.2)
      ((volume.restrict futureCone).prod phaseTwo) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hF' : Measurable (fun a : Four × Angle => F (boostedRestPair a.1 a.2)) :=
    hF.comp measurable_boostedRestPair
  rw [pairSpectral, lintegral_withDensity_eq_lintegral_mul _ measurable_pairSpectralWeight hF,
    lintegral_map hF measurable_boostedRestPair, lintegral_prod _ hF'.aemeasurable,
    lintegral_futureCone hF'.lintegral_prod_right]
  exact lintegral_pair_timelike_rest hF

theorem lintegral_pairSpectral {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂pairSpectral) =
      ∫⁻ P in futureCone, ∫⁻ n : Angle, F (boostedRestPair P n) ∂phaseTwo := by
  have hF' : Measurable (fun a : Four × Angle => F (boostedRestPair a.1 a.2)) :=
    hF.comp measurable_boostedRestPair
  rw [pairSpectral_eq_map, lintegral_map hF measurable_boostedRestPair,
    lintegral_prod _ hF'.aemeasurable]

end QG.Scalar.Scattering
