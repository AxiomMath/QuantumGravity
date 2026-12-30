import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinCompression
import QG.Scalar.Laboratory.NewtonMomentumDyads
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialRestriction

/-! Select the temporal trial before the marked registration. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson Scattering QG.Approximation Fields

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Use the exact retained stage data and trial. Extra properties of
the selected Gram words can be used at both the opening and the waits. -/
theorem newton_selected_dyads {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {β widths : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β widths C₀)
    {G : TrialShellBounds S.core.fullSignedRealization.F.energy (P.rows S.design)
      (c.mass * S.blocks.a) (24 * (c.mass / 4800) / c.mass)}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := S.design)
      (V := physicalReserveData S.core.fullSignedRealization S.blocks
        (trialPhysicalLogCutoff c) S.reserve) S.fit.region G)
    (hT : S.fit.flat = T.joint) :
    ∀ {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)},
      U.fit = S.fit →
      ∀ (b : PhysicalRadialBounds S.low U) (Z : FactorMap (elementaryBoundary c)),
      NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy Z.map completedSectors
        (c.mass * S.blocks.a) (P.rows S.design) →
      ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
        (F : FactorFamily (elementaryBoundary c))
        (hF : F.radial = RadialRegistration.factor S.core b), F.regular = Z →
        ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
          (o : OperatingData completedHilbert),
          let R := newtonRestrictedRadial D.positive D.chart
            (rareReturnRegisteredRadial S b F hF p o)
          R.upper.fit.flat = T.joint ∧
            NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis := by
  obtain ⟨K,hK,cost⟩ := newton_trial_compression T (fun i => (P.support S.design i).1)
    (P.spatial S.design) (EinsteinStages.small c)
    (fun i => (P.support S.design i).2.mono (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))))
  intro U hU b Z test r₀ cap horizon D F hF hZ axes m p o R
  have fit : R.upper.fit.flat = T.joint := by
    change U.fit.flat = _
    rw [hU, hT]
  refine ⟨fit, NewtonMomentumDyads.trial R (lateShear c) whiteBasis
    (S := completedSectors) rfl G (EinsteinStages.small c) hK ?_ ?_⟩
  · rw [fit]
    exact cost
  · change NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy F.regular.map
      completedSectors (c.mass * S.blocks.a) (P.rows S.design)
    rw [hZ]
    exact test

/-- The Einstein selection needs one scalar test at the regular map.
The same five-row test works at every subsequent registration with
that map. The signed evolution can use the retained rounding directly. -/
theorem newton_momentum_einstein {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {β widths : ℕ → ℝ} {C₀ : ℝ} (h : HasEinsteinTrial β widths C₀ S.fit) :
    let x := S.core.fullSignedRealization
    let V := physicalReserveData x S.blocks (trialPhysicalLogCutoff c) S.reserve
    ∃ (P : EinsteinStages S.fit.region β widths C₀)
      (G : TrialShellBounds x.F.energy (P.rows S.design) (c.mass * S.blocks.a)
        (24 * (c.mass / 4800) / c.mass))
      (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := S.design) (V := V) S.fit.region G),
      S.fit.flat = T.joint ∧
      ∀ {U : Canonical.UpperClock.Data S.design V}, U.fit = S.fit →
        ∀ (b : PhysicalRadialBounds S.low U) (Z : FactorMap (elementaryBoundary c)),
        NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy Z.map completedSectors
          (c.mass * S.blocks.a) (P.rows S.design) →
        ∀ {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
          (F : FactorFamily (elementaryBoundary c))
          (hF : F.radial = RadialRegistration.factor S.core b), F.regular = Z →
          ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
            (o : OperatingData completedHilbert),
            let R := newtonRestrictedRadial D.positive D.chart
              (rareReturnRegisteredRadial S b F hF p o)
            R.upper.fit.flat = T.joint ∧
              NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis := by
  intro x V
  obtain ⟨P,G,T,hT⟩ := h
  exact ⟨P,G,T,hT,newton_selected_dyads S P T hT⟩

end QG.Scalar.Laboratory
