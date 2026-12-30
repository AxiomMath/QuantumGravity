import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField

/-! The actual time and lifted spatial jets of the reached configuration.
The unprojected entrance contributes an explicit spatial cutoff tail. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private sourceEval normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- Real configuration readout with its original unprojected entrance. -/
def reachedConfigurationReadout (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) : ℝ :=
  (evalMode Q (sourceDensity s (configurationSources s n a u j)) θ x).re

private theorem reachedConfigurationReadout_add (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) :
    reachedConfigurationReadout s n Q θ x a u j =
      (evalMode Q (sourceDensity s (a j)) θ x).re + (cylinderCutReadout n Q θ x (u (.inl j))).re := by
  unfold reachedConfigurationReadout configurationSources
  change (sourceEval s Q θ x (a j + cylinderCutToSource s n (Or.inl rfl) (u (.inl j)))).re = _
  rw [map_add, Complex.add_re, cylinderCutReadout_apply]
  exact congrArg ((sourceEval s Q θ x (a j)).re + ·) (congrArg Complex.re
    (evalMode_congr_ae Q θ x (cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)))))

/-- Time differentiation of the reached configuration reads the original
cut velocity row exactly. There is no entrance error in this direction. -/
theorem hasDerivAt_reachedConfigurationReadout (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ)
    (hFlow : ∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) t) :
    HasDerivAt (fun τ => reachedConfigurationReadout s n Q θ x a (u τ))
      (fun j => (cylinderCutReadout n Q θ x (u t (.inr (0,j)))).re) t := by
  apply hasDerivAt_pi.mpr
  intro j
  simp only [reachedConfigurationReadout_add]
  exact (hasDerivAt_cylinderCutReadout n Q θ x (hFlow j)).const_add _

/-- In a lifted spatial direction the rate differs from the derivative
of the reached configuration by the discarded initial spatial rate.
Here `v₀` is the original entrance gradient density in cylindrical L². -/
theorem hasLineDerivAt_reachedConfigurationReadout (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (i : Axis) (j : ReducedComponent) (v₀ : CylinderL2)
    (ha : modeSourceNorm 1 1 (sourceDensity s (a j)) < ∞)
    (hFlow : u (.inr (i.succ,j)) = cylinderCut n v₀ + cylinderCutDerivative Q n i (u (.inl j))) :
    HasLineDerivAt ℝ (fun y => reachedConfigurationReadout s n Q θ y a u j)
      ((cylinderCutReadout n Q θ x (u (.inr (i.succ,j)))).re +
        ((evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re -
          (cylinderCutReadout n Q θ x v₀).re)) x (axis i) := by
  let f := sourceDensity s (a j)
  have hf := sourceDensity_measurable s (a j)
  have hI := phaseFrequencyIntegrable_of_modeNorm hf ha
  have hM := phaseFrequency_firstMoment Q hf ha
  have hD := ((contDiff_one_evalMode Q θ hf hI hM).differentiable one_ne_zero x).hasFDerivAt
  have hEntrance := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := axis i)
  simp only [ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q θ x i hf hI hM] at hEntrance
  have hInc := hasLineDerivAt_cylinderCutReadout n Q θ x i (u (.inl j))
  have hReadCut (v : CylinderL2) : cylinderCutReadout n Q θ x (cylinderCut n v) =
      cylinderCutReadout n Q θ x v := by
    simp only [cylinderCutReadout_apply, cylinderCut_idem]
  simp only [reachedConfigurationReadout_add]
  refine (hEntrance.add hInc).congr_deriv ?_
  rw [hFlow, map_add, hReadCut, Complex.add_re]
  simp only [Complex.reCLM_apply]
  abel

/-- For the actual compressed evolution the time derivative of each
normalized undivided coefficient has only the reached velocity cost.
The hypotheses concern a neighborhood contained in the fitted real
chart of that same trajectory. -/
theorem exists_hasDerivAt_cylinderUndividedCoefficient_on_reached_flow (c : Constants)
    (k : Option ReducedCoefficient) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q θ : ℝ) (x : Space3)
      (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (t : ℝ),
      let z τ := reachedConfigurationReadout s n Q θ x a (u τ)
      let v j := (cylinderCutReadout n Q θ x (u t (.inr (0,j)))).re
      ‖z t‖ < δ →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ j, HasDerivAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) t) →
      (∀ᶠ τ in 𝓝 t, (u τ).FourierReal ∧ P.Fits s (configurationSources s n a (u τ)) ∧
        M.Fits s (configurationSources s n a (u τ)) ∧
        (∀ i, z τ ∈ eball (0 : ReducedComponent → ℝ) (P.radius i)) ∧
        z τ ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
      let g τ := (evalMode Q (fun l ξ => cylinderUndividedCoefficient P M s
        (configurationSources s n a (u τ)) k (l,ξ)) θ x).re
      ‖g t‖ ≤ K * ‖z t‖ ∧ ∃ dg : ℝ, HasDerivAt g dg t ∧ ‖dg‖ ≤ K * ‖v‖ := by
  obtain ⟨δ,K,hδ,hK,hRead⟩ := exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c k
  refine ⟨δ,K,hδ,hK,?_⟩
  intro P M s n Q θ x a u t z v hSmall ha hFlow hChart g
  have hz : HasDerivAt z v t := hasDerivAt_reachedConfigurationReadout s n Q θ x a u t hFlow
  refine hRead P M s Q (fun τ => configurationSources s n a (u τ)) (fun _ => θ)
      (fun _ => x) z t v hSmall hz ?_
  filter_upwards [hChart] with τ ⟨hu,hP,hM,hRad,hRadM⟩
  refine ⟨hP,hM,hRad,hRadM,fun j => ?_⟩
  exact evalMode_eq_ofReal_re
    (modeConjugateSymmetric_configurationSources s n a ha (u τ) hu j) θ x

end QG.Scalar.Geometry.AuxiliaryPrice
