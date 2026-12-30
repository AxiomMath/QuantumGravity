import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierSpatialEntranceTail

/-! Full lifted configuration derivatives on the actual cutoff flow
inherit the projected rate bound and the original entrance tail. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private hasDerivAt_evalMode_lifted_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

/-- The actual full lifted derivative is read with the same cutoff and
entrance witness as the projected spatial rate. Its discarded entrance
price decreases with the order-eight tail. -/
theorem exists_reached_liftedConfigurationGradient_readout_le :
    ∃ J : ℝ, 0 ≤ J ∧
      ∀ {s : ℕ}, 2 ≤ s → ∀ (n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (i : Axis)
      (g : ReducedComponent → CylinderL2) {W B : ℝ}, 0 ≤ B → 0 ≤ W →
      (∀ j l, (fun k => g j (l,k)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ j, u (.inr (i.succ,j)) = cylinderCut n (g j) + cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ j, eLpNorm (cylinderWeightedMode 4 (fun l k => g j (l,k))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B) →
      (∀ j θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr (i.succ,j)))).re‖ ≤ W) →
      ∀ θ x, ‖fun j => (evalMode Q (phaseModeDerivative Q i
        (sourceDensity s (configurationSources s n a u j))) θ x).re‖ ≤
        W + J * (1+(n : ℝ)^2)⁻¹ * B := by
  obtain ⟨J,hJ,hTail⟩ := exists_spatialEntranceTail_value_and_derivative_le
  refine ⟨J,hJ,?_⟩
  intro s hs n Q a u i g W B hB hW₀ hg hComp hG hW θ x
  let d (j : ReducedComponent) := phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j))
  have hPos : 0 ≤ W + J * (1+(n : ℝ)^2)⁻¹ * B := by positivity
  apply (pi_norm_le_iff_of_nonneg hPos).mpr
  intro j
  let f := sourceDensity s (configurationSources s n a u j)
  let f₀ := sourceDensity s (a j)
  let l (r : ℝ) := x + r • axis i
  have hMoment₀ : modeSourceNorm 1 1 f₀ < ∞ :=
    (modeSourceNorm_order_mono (by omega) 1 _).trans_lt ((modeSourceNorm_sourceDensity s (a j)).trans_lt enorm_lt_top)
  have hMoment : modeSourceNorm 1 1 f < ∞ :=
    (modeSourceNorm_order_mono (by omega) 1 _).trans_lt
      ((modeSourceNorm_sourceDensity s (configurationSources s n a u j)).trans_lt enorm_lt_top)
  have hExact := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_evalMode_lifted_axis Q θ x i (sourceDensity_measurable s (configurationSources s n a u j)) hMoment)
  have hCompDeriv := hasLineDerivAt_reachedConfigurationReadout s n Q θ x a u i j (g j) hMoment₀ (hComp j)
  have hEq :
      (evalMode Q (d j) θ x).re =
        (cylinderCutReadout n Q θ x (u (.inr (i.succ,j)))).re +
        ((evalMode Q (phaseModeDerivative Q i f₀) θ x).re - (cylinderCutReadout n Q θ x (g j)).re) :=
    hExact.unique hCompDeriv
  let φ := θ + Q*x 2 - 0*x 2
  have hvmode (v : CylinderL2) : cylinderCutReadout n 0 φ x v = cylinderCutReadout n Q θ x v := by
    rw [cylinderCutReadout_apply,cylinderCutReadout_apply]
    exact evalMode_change_carrier 0 Q θ x _
  have hgMode := evalMode_change_carrier 0 Q θ x (phaseModeDerivative Q i f₀)
  change ‖(evalMode Q (d j) θ x).re‖ ≤ _
  rw [hEq, ← hvmode, ← hgMode, ← hvmode]
  refine (norm_add_le _ _).trans (add_le_add (hW j φ x) ?_)
  exact (by simpa only [Real.norm_eq_abs,realEnvelopeMode] using
    ((hTail s n hs Q i (a j) (g j) (hg j) hB (hG j)).2 (x,φ)).1)

end QG.Scalar.Geometry.AuxiliaryPrice
