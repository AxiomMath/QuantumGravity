import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

/-! The normalized count carrier and its adjoint have the exact total
occupation and active count supports. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_trialAnnularAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)

private theorem trialAnnularFockLabelledInput_congr {u v : H.E}
    (h : ∀ᵐ z ∂trialAnnularMeasure V p q, F.wave (p+q) u (Fin.append z.1 z.2) =
      F.wave (p+q) v (Fin.append z.1 z.2)) :
    trialAnnularFockLabelledInput F hV p q u = trialAnnularFockLabelledInput F hV p q v := by
  simp only [trialAnnularFockLabelledInput_apply]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (trialAnnularInput_ae_eq (V := V) (F.valid (p+q) u)),
    ae_all_iff.mpr (trialAnnularInput_ae_eq (V := V) (F.valid (p+q) v)), h] with z hu hv hz
  ext i
  rw [hu i, hv i]
  simp only [trialAnnularRestrict, hz]

theorem trialAnnularFockLabelledInput_number (u : H.E) :
    trialAnnularFockLabelledInput F hV p q (F.number.P {((p+q : ℕ) : ℝ)} u) =
      trialAnnularFockLabelledInput F hV p q u := by
  apply trialAnnularFockLabelledInput_congr
  have h : ∀ᵐ k ∂volume, F.wave (p+q) (F.number.P {((p+q : ℕ) : ℝ)} u) k =
      F.wave (p+q) u k := by
    simpa using F.count {((p+q : ℕ) : ℝ)} (measurableSet_singleton _) (p+q) u
  exact ae_trialAnnularAppend hV p q h

theorem trialAnnularFockLabelledInput_activeCount (u : H.E) :
    trialAnnularFockLabelledInput F hV p q ((trialActiveCountSpectrum F hV).P {p} u) =
      trialAnnularFockLabelledInput F hV p q u := by
  apply trialAnnularFockLabelledInput_congr
  have hmem : ∀ᵐ z ∂trialAnnularMeasure V p q,
      Fin.append z.1 z.2 ∈ trialActiveCountEvent V (p+q) p := by
    have hA := (trialAnnularAppend_measurePreserving hV p q).quasiMeasurePreserving.ae
      (ae_restrict_mem (μ := (volume : Measure (Shell (p+q))))
        (trialActivePattern_measurable hV (trialAnnularPattern p q)))
    filter_upwards [hA] with z hz
    rw [trialAnnularAppend_apply] at hz
    change trialActiveLegs V (Fin.append z.1 z.2) = trialAnnularPattern p q at hz
    change (trialActiveLegs V (Fin.append z.1 z.2)).card = p
    rw [hz, card_trialAnnularPattern]
  filter_upwards [hmem, ae_trialAnnularAppend hV p q (trialActiveCountSpectrum_wave F hV (p+q) p u)]
    with z hz h
  exact h.trans (indicator_of_mem hz _)

theorem trialAnnularFockLabelledInput_adjoint_number
    (v : Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)) :
    F.number.P {((p+q : ℕ) : ℝ)} ((trialAnnularFockLabelledInput F hV p q).adjoint v) =
      (trialAnnularFockLabelledInput F hV p q).adjoint v := by
  let T := trialAnnularFockLabelledInput F hV p q
  let P := F.number.P {((p+q : ℕ) : ℝ)}
  have h : T.comp P = T := ContinuousLinearMap.ext (trialAnnularFockLabelledInput_number F hV p q)
  have hP : P.adjoint = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (F.number.symm _ (measurableSet_singleton _))
  have hh := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, hP] at hh
  exact DFunLike.congr_fun hh v

theorem trialAnnularFockLabelledInput_adjoint_activeCount
    (v : Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)) :
    (trialActiveCountSpectrum F hV).P {p} ((trialAnnularFockLabelledInput F hV p q).adjoint v) =
      (trialAnnularFockLabelledInput F hV p q).adjoint v := by
  let T := trialAnnularFockLabelledInput F hV p q
  let P := (trialActiveCountSpectrum F hV).P {p}
  have h : T.comp P = T := ContinuousLinearMap.ext (trialAnnularFockLabelledInput_activeCount F hV p q)
  have hP : P.adjoint = P := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    ((trialActiveCountSpectrum F hV).symm _ (measurableSet_singleton _))
  have hh := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, hP] at hh
  exact DFunLike.congr_fun hh v

end QG.Scalar.Scattering
