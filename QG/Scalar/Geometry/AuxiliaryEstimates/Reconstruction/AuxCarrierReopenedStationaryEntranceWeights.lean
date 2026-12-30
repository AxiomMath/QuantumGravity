import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedAffineEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! The frozen affine source has all the weights of the selected stationary slice. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The common physical entrance identifies the affine value density
with the same stationary value witness in every harmonic. -/
theorem CarrierAffineEntrancePrices.value_weights_of_selected
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {S Q B L : ℝ} {d : CarrierData} {a₀ : ℝ → Aux}
    {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
    (W : CarrierStationaryWindow c B) (E : CarrierEntranceSlice c Q d a₀)
    (hSelect : selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development))
    (hTrace : E.AgreesOn V G univ)
    (hPrice : CarrierAffineEntrancePrices P M Q (weakScale S) L a v₀ V G) :
    ∀ j m, modeSourceNorm m 1 (sourceDensity 2 (a j)) < ∞ := by
  classical
  have hs : Nonempty (CarrierStationaryInput c B W.radius S Q
      W.valueBudget W.rateBudget W.slowBudget d) := by
    by_contra h
    simp [selectedCarrierEntrance,h] at hSelect
  let X := W.chooseInput hs
  have hDev : X.slice.development = E.development :=
    congrArg Prod.snd (Option.some.inj ((W.selected_eq hs).symm.trans hSelect))
  intro j m
  have ha : modeSourceNorm 2 1 (sourceDensity 2 (a j)) < ∞ :=
    (modeSourceNorm_sourceDensity 2 (a j)).trans_lt enorm_lt_top
  have hEq := evalMode_injective_ae Q (sourceDensity_measurable 2 (a j)) (X.value_measurable j)
    ha (X.value_high j 45) fun θ x => by
      rw [evalMode_congr_ae Q θ x (hPrice.valueRep j),
        (hTrace θ).1 j x (mem_univ _), (X.jet θ).1 j x (mem_univ _), hDev]
  exact (modeSourceNorm_congr_ae hEq).trans_lt (X.value_high j m)

end QG.Scalar.Geometry.AuxiliaryPrice
