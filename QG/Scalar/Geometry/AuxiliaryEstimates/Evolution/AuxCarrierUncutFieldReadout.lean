import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut

/-! Spatial and temporal derivatives of the reconstructed uncut fields. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  (U : CarrierUncutEvolution c P M Q ρ a v₀)

/-- The increment and the original initial configuration are evaluated at
one phase and at the same physical point. -/
theorem CarrierUncutEvolution.configuration_readout {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (j : ReducedComponent) (θ : ℝ) (x : Space3) :
    evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ x =
      evalMode Q (sourceDensity 2 (a j)) θ x + evalMode Q (fun l k => U.state t (.inl j) (l,k)) θ x := by
  rw [evalMode_congr_ae Q θ x (sourceDensity_add 2 (a j) (U.increment t j))]
  rw [evalMode_add Q θ x (fun l => (sourceDensity_measurable 2 (a j) l).aestronglyMeasurable)
    (fun l => (sourceDensity_measurable 2 (U.increment t j) l).aestronglyMeasurable)
    (by rw [modeSourceNorm_sourceDensity]; exact enorm_lt_top)
    (by rw [modeSourceNorm_sourceDensity]; exact enorm_lt_top)]
  rw [evalMode_congr_ae Q θ x (U.increment_density t ht j)]

/-- The physical time derivative of the full configuration is exactly the
zeroth velocity slot of the same uncut solution. -/
theorem CarrierUncutEvolution.hasDerivAt_configuration_readout {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ)
    (j : ReducedComponent) (θ : ℝ) (x : Space3) :
    HasDerivAt (fun τ => (evalMode Q (sourceDensity 2 (a j + U.increment τ j)) θ x).re)
      (evalMode Q (fun l k => U.state t (.inr (0,j)) (l,k)) θ x).re t := by
  have hEq := ((hasDerivAt_pi.mp (U.time t ht)) (.inl j)).unique (U.hasDerivAt_configuration ht j)
  have hD := U.time_readout t ht (.inl j) θ x
  rw [hEq] at hD
  refine (hD.const_add (evalMode Q (sourceDensity 2 (a j)) θ x).re).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo.mem_nhds ht : Ioo (-ρ) ρ ∈ nhds t)] with r hr
  rw [U.configuration_readout (Ioo_subset_Icc_self hr), Complex.add_re]

/-- The spatial line derivative of every uncut state component is the
readout of its original shifted Fourier derivative. -/
theorem CarrierUncutEvolution.hasLineDerivAt_state_readout {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (b : ReducedState) (i : Axis) (θ : ℝ) (x : Space3) :
    HasLineDerivAt ℝ (fun y => (evalMode Q (fun l k => U.state t b (l,k)) θ y).re)
      (evalMode Q (fun l k => U.gradient t i b (l,k)) θ x).re x (axis i) := by
  let f : ModeDensity := fun l k => U.state t b (l,k)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable (U.state t b)).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨H,hH,hBound⟩ := U.state_high
  have h5 := hBound t ht b
  have h3 : MemLp (cylinderWeightedMode 3 f) 2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono 3 5 (by decide) (U.state t b)).trans h5).trans_lt hH
  obtain ⟨hPrice,_⟩ := developedSource_prices_finite_of_cylinderL2 1 hf h3
  have hI := phaseFrequencyIntegrable_of_modeNorm hf hPrice
  have hM := phaseFrequency_firstMoment Q hf hPrice
  have hD := ((contDiff_one_evalMode Q θ hf hI hM).differentiable one_ne_zero x).hasFDerivAt
  have hLine := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := axis i)
  simp only [ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q θ x i hf hI hM] at hLine
  have hEval := evalMode_congr_ae Q θ x (cylinder_ae_section (U.gradient_density t ht i b))
  rw [hEval]
  exact hLine

end QG.Scalar.Geometry.AuxiliaryPrice
