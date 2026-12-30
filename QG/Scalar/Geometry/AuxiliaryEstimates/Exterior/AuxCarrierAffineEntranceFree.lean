import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues

/-! The order-45 free configuration and its exact shifted derivative.
The covariant free contribution has just the spatial metric and scalar. -/

noncomputable section
open MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeSourceNorm_zero' freeCarrierConst_one freeCarrierConst_metric from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCanonicalCarrier

def carrierAffineFreeConfiguration (c : Constants) (u : CarrierData) : ReducedComponent → ModeDensity
  | .inl (i,j) =>
    Fin.cases (fun _ => 0) (fun i => Fin.cases 0
      (fun j => carrierFreeValues c u (.inl (i,j)))) i j
  | .inr _ => harmonic (u.q sc)

theorem carrierAffineFreeConfiguration_measurable (c : Constants) (u : CarrierData) :
    ∀ j l, Measurable (carrierAffineFreeConfiguration c u j l) := by
  rintro (⟨i,j⟩ | ⟨⟩) l
  · induction i using Fin.cases <;> induction j using Fin.cases
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · simpa only [carrierAffineFreeConfiguration, Fin.cases_succ] using
        (carrierFreeValues_measurable c u (.inl (_, _)) l)
  · exact carrier_harmonic_measurable ((u.regular sc).1.2.1 0).continuous l

theorem carrierAffineFreeConfiguration_price (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u) :
    ∀ j, modeSourceNorm 45 2 (carrierAffineFreeConfiguration c u j) ≤
      freeCarrierConstant c * ENNReal.ofReal (B * weakScale S^2) := by
  have hq (i) : modeSourceNorm 45 2 (harmonic (u.q i)) ≤ ENNReal.ofReal (B * weakScale S^2) :=
    (modeSourceNorm_harmonic_le_aNorm 45 (Or.inr rfl) _).trans
      (le_self_add.trans (le_self_add.trans (hu.1.2.2.2.2 i).1))
  rintro (⟨i,j⟩ | ⟨⟩)
  · induction i using Fin.cases <;> induction j using Fin.cases
    all_goals
      simp only [carrierAffineFreeConfiguration, Fin.cases_zero, Fin.cases_succ,
        modeSourceNorm_zero', carrierFreeValues, modeSourceNorm_const_mul, zero_le]
    exact mul_le_mul' (freeCarrierConst_metric c) (hq _)
  · exact (hq _).trans (le_mul_of_one_le_left bot_le (freeCarrierConst_one c))

theorem carrierFreeRates_ae_phaseModeDerivative_affineFree (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u) (d i j : Axis) (l : ℤ) :
    carrierFreeRates c Q u (.inl (d,i,j)) l =ᵐ[volume]
      phaseModeDerivative Q d (carrierAffineFreeConfiguration c u (.inl (i.succ,j.succ))) l := by
  filter_upwards [carrier_harmonic_modulationD_ae hu (tt i j) d l] with ξ hξ
  simp only [carrierAffineFreeConfiguration, Fin.cases_succ, carrierFreeValues, carrierFreeRates,
    phaseModeDerivative] at hξ ⊢
  rw [hξ]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
