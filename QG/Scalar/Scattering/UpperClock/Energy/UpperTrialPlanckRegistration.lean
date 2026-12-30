import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckBand
import QG.Scalar.Fields.Newton.Profiles.NewtonChartTrial
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial
import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
import QG.Scalar.Integration.Propagation.RegisteredWindowSelection

/-! The physical normalization and measured band survive both radial
decisions, registration at either cut, and restriction to the chosen slab. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Witness Boson QG.Approximation Canonical Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Choose a scale cap before the reserve sequence, windows, split
and delays. On the actual common registration the same fitted spectrum
retains the exact saturation coefficient and the applied signed row. -/
theorem exists_trialPlanckRegistration (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A),
      S.blocks.a ≤ a₀ →
      ∀ {b ℓ : ℕ → ℝ} {C₀ : ℝ}, HasControlledEinsteinTrial b ℓ C₀ S.fit →
      0 < C₀ → Tendsto b atTop atTop → Tendsto ℓ atTop atTop →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs}, QG.Scalar.Integration.RegisteredContinuation.WindowTests E
        (newtonWickCost c S.blocks.a b ℓ) S.design.windows S.blocks.trialPower →
      ∀ {U : UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (B : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {r₀ cap horizon : ℝ} (H : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
        (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = RadialRegistration.factor S.core B)
        {P : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
      let R := newtonSelectedRadial S H F p o B hF
      let X := H.final F p (RadialRegistration.operating S.core o)
      R.upper.fit.flat = S.fit.flat ∧
      ∃ (W : EinsteinStages R.upper.fit.region b ℓ C₀)
        (G : TrialShellBounds X.F.energy (W.rows R.d) (c.mass*R.V.blocks.a) (24*(c.mass/4800)/c.mass))
        (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) R.upper.fit.region G),
        R.upper.fit.flat = T.joint ∧ W.controls ∧ W.b₀ = c.mass^3/230400 ∧
        newtonOpeningBudget c * Real.sqrt R.V.blocks.a ≤ min 1 W.b₀ ∧
        TrialPlanckBand R.d W completedSectors := by
  obtain ⟨a₀,ha₀,hscale⟩ := exists_trialOrderedTaylorScale c (newtonOpeningBudget c)
  refine ⟨a₀,ha₀,?_⟩
  intro A S ha b ℓ C₀ htrial hC hb hℓ E htests U B hU r₀ cap horizon H F hF P m p o R X
  let R₀ := rareReturnRegisteredRadial S B F hF p o
  obtain ⟨hflat,ht⟩ := newton_controlled_selected_trial S B hU htrial F hF p o
  have hchart : HasControlledEinsteinTrial b ℓ C₀ R.upper.fit :=
    newton_controlled_chart_trial H.positive H.chart R₀ ht
  obtain ⟨W,G,T,hT,hW⟩ := hchart
  have hsmall := hscale ⟨R.upper.fit.region.a_pos,ha⟩ W hW
  have hTaylor : newtonTaylorBudget c * Real.sqrt R.V.blocks.a ≤ min 1 W.b₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hsmall
  have hcost : ∀ᶠ r in atTop, newtonWickCost c S.blocks.a b ℓ (S.design.windows.stage r) ≤ r :=
    (eventually_ge_atTop ((2:ℝ)^S.blocks.trialPower)).mono fun r hr => (htests r hr).1
  exact ⟨hflat,W,G,T,hT,hW,hW.b₀_eq,hsmall,
    trialPlanckBand R.d W completedSectors hW hC hb rfl hTaylor (hℓ.eventually_ge_atTop 1) hcost⟩

end QG.Scalar.Scattering
