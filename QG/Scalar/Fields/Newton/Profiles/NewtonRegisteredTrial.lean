import QG.Scalar.Scattering.RadialRegistrationUpper
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledEinsteinTrial

/-! Preservation of the selected Einstein trial on the registered upper cut. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Witness Boson QG.Approximation Canonical QG.Scalar.Scattering
open scoped Polynomial
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialWeightedGramWindowed from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialStageTaylorWickWithTaper from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

/-- The ordered stage word depends on the common free Fock data. -/
private theorem registeredGramSoft {c : Constants} {P : WeightedAxes} {p : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P p)
    (o : OperatingData completedHilbert) (f : CellRegion.Profiles) (j : ℕ) (hj : 3 ≤ j)
    {a r b : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
    (s H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) :
    trialOrderedGramSoft (QG.Scalar.Integration.finalCut F plan o) f j hj ha hr hb hbj s H L hL ps =
      trialOrderedGramSoft (RadialRegistration.before c o.comparison) f j hj ha hr hb hbj s H L hL ps := by
  delta trialOrderedGramSoft trialOrderedGramCopy trialOrderedEnergyCopy trialOrderedPhysicalCopy
    trialOrderedPhysicalGate trialOrderedPhysicalSlack trialOrderedRead realizedSectors
    trialOrderedPhysicalMass trialStagePhysicalTaylorWick trialStageTaylorWickAtLowerEdge
    trialStageTaylorWickWithTaper trialRealTaylorWickSum trialPairedWindowedFockRow
    trialOrderedOneGram trialOrderedReserveGram trialStagePhysicalWeightedGram
    trialPhysicalWeightedGram trialWeightedGramWindowed trialWindowedCartesianFockSeries
  rfl

set_option maxHeartbeats 800000 in
private theorem registered_control_transport {c : Constants} {P : WeightedAxes} {p : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P p)
    (o : OperatingData completedHilbert) {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
    {d : RadialDelay.Design c M}
    {V : CellReserve.Data (RadialRegistration.before c o.comparison) M ϑ}
    (U : UpperClock.Data (x := RadialRegistration.before c o.comparison) d V)
    {b L : ℕ → ℝ} {C₀ : ℝ}
    (S : EinsteinStages U.fit.region b L C₀)
    (G : TrialShellBounds (RadialRegistration.before c o.comparison).F.energy
      (S.rows d) (c.mass*V.blocks.a) (24*(c.mass/4800)/c.mass))
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) U.fit.region G) (hT : U.fit.flat = T.joint) :
    let Z := RadialRegistration.upper F plan o U
    ∃ (R : EinsteinStages Z.fit.region b L C₀)
      (D : TrialShellBounds (QG.Scalar.Integration.finalCut F plan o).F.energy
        (R.rows d) (c.mass*V.blocks.a) (24*(c.mass/4800)/c.mass))
      (I : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := RadialRegistration.reserve F plan o V) Z.fit.region D),
      Z.fit.flat = I.joint ∧ (S.controls → R.controls) := by
  intro Z
  let A := (RadialRegistration.upper F plan o U).fit.region
  let R : EinsteinStages A b L C₀ := {
    profiles := S.profiles
    b₀ := S.b₀
    positive := S.positive
    first := S.first
    start := S.start
    lower := S.lower
    upper := S.upper
    widths := S.widths
    words := fun j =>
      let W := S.words j
      ⟨W.saturation, W.slack, W.onset, W.onset_le, W.saturation_zero,
        W.saturation_jets, W.slack_jets, by
          intro r hr
          have h := W.physical r hr
          dsimp only at h ⊢
          rw [registeredGramSoft F plan o]
          delta CellFrame.decaysOnFree at h ⊢
          exact h⟩
    paid := S.paid }
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · exact G
  · exact ⟨T.firstCoefficient, T.secondCoefficient, T.rows, T.joint, T.rowJoint,
      T.exhausts, T.decisions, T.energySupport, T.firstChoice, T.secondBudget, T.secondEnergy,
      T.rawAtoms, T.spatial, T.reducesActive, T.outside, T.activeEvent⟩
  · exact hT
  · intro hP j
    obtain ⟨hd, hSize, hSlack, C, hC, hPoly, hWick⟩ := hP j
    refine ⟨hd, hSize, hSlack, C, hC, hPoly, ?_⟩
    intro q hq hq' r hr
    exact hWick q hq hq' r hr

/-- The registered upper clock uses the original physical words, both row
decisions, and the same joint resolution as the clock before registration. -/
theorem newton_registered_trial {c : Constants} {P : WeightedAxes} {p : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P p)
    (o : OperatingData completedHilbert) {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
    {d : RadialDelay.Design c M}
    {V : CellReserve.Data (RadialRegistration.before c o.comparison) M ϑ}
    (U : UpperClock.Data (x := RadialRegistration.before c o.comparison) d V)
    {b L : ℕ → ℝ} {C₀ : ℝ} :
    HasEinsteinTrial b L C₀ U.fit → HasEinsteinTrial b L C₀ (RadialRegistration.upper F plan o U).fit := by
  rintro ⟨S, G, T, hT⟩
  obtain ⟨R,D,I,hI,_⟩ := registered_control_transport F plan o U S G T hT
  exact ⟨R,D,I,hI⟩

/-- Both spectral ranges and the common Wick bound survive the marked registration. -/
theorem newton_controlled_registered_trial {c : Constants} {P : WeightedAxes} {p : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P p)
    (o : OperatingData completedHilbert) {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
    {d : RadialDelay.Design c M}
    {V : CellReserve.Data (RadialRegistration.before c o.comparison) M ϑ}
    (U : UpperClock.Data (x := RadialRegistration.before c o.comparison) d V)
    {b L : ℕ → ℝ} {C₀ : ℝ} :
    HasControlledEinsteinTrial b L C₀ U.fit →
      HasControlledEinsteinTrial b L C₀ (RadialRegistration.upper F plan o U).fit := by
  rintro ⟨S, G, T, hT, hS⟩
  obtain ⟨R,D,I,hI,hC⟩ := registered_control_transport F plan o U S G T hT
  exact ⟨R,D,I,hI,hC hS⟩

end QG.Scalar.Fields
