import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues

/-! All ordinary Fourier moments of the covariant configuration on the entrance graph. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

open private CarrierValueSlot covariantValue covariantValue_zero analyticAt_covariantValue
  initialValueBudget initialValueBudget_tendsto from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues
open private finiteAnalyticMode_retains_series from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates
open private envelopeTranslated_affineSum_ae envelopeTranslatedJetMode_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationFixedPoint

set_option maxHeartbeats 2000000

/-- The original covariant configuration has every fixed ordinary Fourier L¹ price. -/
theorem eventually_carrierReducedValues_with_envelopeMoments (c : Constants) (B L : ℝ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 45 x (z j)) →
      ∃ V : ReducedComponent → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ j, ModeConjugateSymmetric (V j)) ∧
        (∀ j, modeSourceNorm 45 1 (V j) ≤ K *
          ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
            affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        (∀ j m, modeSourceNorm m 1 (V j) < ⊤) ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            (∀ i j, evalMode Q (V (.inl (i,j))) t x =
              ((liftMetric c y a x i j - flat4 i j : ℝ) : ℂ)) ∧
            evalMode Q (V (.inr ())) t x = (position y sc x : ℂ) := by
  obtain ⟨P, r, hr, hrP, K, hK, hA⟩ := finiteAnalyticMode_retains_series 45 covariantValue analyticAt_covariantValue
  let A := fun j => coordinateTaylorCoefficient (P j)
  let b := initialValueBudget c B L
  have hb := initialValueBudget_tendsto c B L
  have hN : normalizedProductConstant 45 * (Fintype.card CarrierValueSlot : ℝ≥0∞) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (by simp)
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  have h₁ : Tendsto (fun S => ‖(auxFourierNormalization : ℂ)‖ₑ * b S) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb
      (Or.inr (show ‖(auxFourierNormalization : ℂ)‖ₑ < ⊤ from enorm_lt_top).ne)
  have h₂ : Tendsto (fun S => normalizedProductConstant 45 *
      ((Fintype.card CarrierValueSlot : ℝ≥0∞) * b S)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using ENNReal.Tendsto.const_mul hb (Or.inr hN.ne)
  refine ⟨K, hK, ?_⟩
  filter_upwards [h₁.eventually_lt_const hr', h₂.eventually_lt_const hr'] with S hE hT
  intro Q u hu z hz hPrice hzOrbit
  let F : CarrierValueSlot → ModeDensity :=
    Sum.elim (affineCarrierValues 45 (carrierFreeValues c u) z) (fun _ => harmonic (u.q sc))
  obtain ⟨hScalar, hScalarRead⟩ := carrier_scalarConfiguration hu
  have hF : ∀ i l, Measurable (F i l) := by
    rintro (i|i) l
    · exact affineCarrierValues_measurable (carrierFreeValues_measurable c u) z i l
    · exact carrier_harmonic_measurable ((u.regular sc).1.2.1 0).continuous l
  have hReal : ∀ i, ModeConjugateSymmetric (F i) := by
    rintro (i|i)
    · exact affineCarrierValues_reality (carrierFreeValues_reality c u) hz i
    · exact carrier_harmonic_reality (u.q sc)
  have hzE : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hPrice
  have hFcost : ∀ i, modeSourceNorm 45 1 (F i) ≤ b S := by
    rintro (i|i)
    · exact (affineCarrierValues_bound z i).trans (add_le_add
        (((CarrierInput_freeBudgets (s := 45) le_rfl c hu).1 i).trans
          (mul_le_mul' le_self_add le_rfl)) (mul_le_mul_right hzE _))
    · exact hScalar.trans (calc
        _ = 1 * ENNReal.ofReal (B * weakScale S ^ 2) := (one_mul _).symm
        _ ≤ (freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) :=
          mul_le_mul' (le_add_left le_rfl) le_rfl
        _ ≤ b S := le_self_add)
  have hsubst (j : ReducedComponent) :=
    (hA j).1 F (b S) hF hFcost (initialValueBudget_lt_top c B L S) hE.le hT.le
  obtain ⟨hMoments, _, _⟩ := carrierFree_sourceMoments c hu.2 Q 45
  obtain ⟨hFree, _, _⟩ := CarrierInput_freeBudgets (s := 45) le_rfl c hu
  have hFreeOrbit (i : ValueIndex) : HasSmoothEnvelopeOrbit 45 1 (carrierFreeValues c u i) :=
    sourceEnvelopeTranslation_exists (carrierFreeValues_measurable c u i)
      ((hFree i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top))
      (hMoments i)
  have hFOrbit (i : CarrierValueSlot) : HasSmoothEnvelopeOrbit 45 1 (F i) := by
    rcases i with i | i
    · choose H hH hD using hFreeOrbit
      let Z (x : ℝ × Space3) := fun j => envelopeTranslateModeGraph 45 x (z j)
      refine ⟨fun x => H i x + affineValueCorrectionCLM Q i (Z x),
        (hH i).add (((affineValueCorrectionCLM Q i).restrictScalars ℝ).contDiff.comp hzOrbit), ?_⟩
      intro x l
      exact (affineValueSource_density 45 (fun j => H j x) (fun j => hD j x) (Z x) i l).trans
        (envelopeTranslated_affineSum_ae x (auxiliaryValueEntry i) (carrierFreeValues c u i)
          (fun b n => envelopeTranslatedJetMode_ae 45 x z (.inl b) n) l)
    · refine sourceEnvelopeTranslation_exists (hF (.inr i))
        ((hFcost (.inr i)).trans_lt (initialValueBudget_lt_top c B L S)) ?_
      exact sourceMoment_envelope_lt_top_of_all_weights 45 1 (hF (.inr i)) fun n =>
        (rapid_periodic_harmonic_prices (contDiff_infty.mpr (u.regular sc).1.2.1)
          (u.regular sc).1.1 (hu.2 sc).1 _).1
  have hHigh (j : ReducedComponent) (m : ℕ) : modeSourceNorm m 1 (modeTaylorSeries (A j) F) < ⊤ :=
    modeSourceNorm_lt_top_of_smoothEnvelopeOrbit
      (fun l => ((hsubst j).1 l).aestronglyMeasurable)
      (modeTaylorSeries_hasSmoothEnvelopeOrbit (P j) hr (hrP j) hF hFOrbit
        (initialValueBudget_lt_top c B L S) hFcost hT) m
  refine ⟨fun j => modeTaylorSeries (A j) F, fun j => (hsubst j).1,
    fun j => modeTaylorSeries_reality (A j) hReal, fun j => (hsubst j).2.1, hHigh, ?_⟩
  intro t y hy hRead x
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
  let v : CarrierValueSlot → ℝ :=
    Sum.elim (densityValueOffset (baseDensityValues c y a x)) (fun _ => position y sc x)
  have hread : ∀ i, evalMode Q (F i) t x = (v i : ℂ) := by
    rintro (i|i)
    · exact (evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hRead x).1 i
    · exact (hScalarRead t x).trans (congrArg Complex.ofReal (congrFun (hRead sc).1 x).symm)
  have hvalue (j : ReducedComponent) :
      evalMode Q (modeTaylorSeries (A j) F) t x = (covariantValue j v : ℂ) := by
    simpa only [covariantValue_zero, Complex.ofReal_zero, zero_add] using (hsubst j).2.2 Q t x v hread
  refine ⟨fun i j => ?_, hvalue (.inr ())⟩
  rw [hvalue]
  simp only [covariantValue, v, Sum.elim_inl, perturbValues_densityValueOffset]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
