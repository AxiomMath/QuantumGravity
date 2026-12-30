import QG.Scalar.Laboratory.Newton.Flow.NewtonBandWait
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinDyads
import QG.Scalar.Laboratory.Newton.Flow.NewtonFullDyadTest

/-! The seven temporal comparisons at the selected Einstein stages. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Witness Boson Scattering QG.Approximation Fields

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Fix the dyads and the regular map before the placement. The signed
test on D.e supplies the seven trial exits at every registration with
that map and the same physical radial product. -/
theorem newton_einstein_wait {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {β widths : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β widths C₀)
    {G : TrialShellBounds S.core.fullSignedRealization.F.energy (P.rows S.design)
      (c.mass * S.blocks.a) (24 * (c.mass / 4800) / c.mass)}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := S.design)
      (V := physicalReserveData S.core.fullSignedRealization S.blocks
        (trialPhysicalLogCutoff c) S.reserve) S.fit.region G)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (hFlat : U.fit.flat = T.joint)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    (Z : FactorMap (elementaryBoundary c)) {weight : NewtonWeight}
    (wait : NewtonTrialFits D.e D.S D.δ (fun z _ t =>
      NewtonBandWait (lateShear c) completedSectors Z.map (c.mass * S.blocks.a)
        (P.rows S.design) z (D.e.flow (energyData c z) t) t weight))
    (F : FactorFamily (elementaryBoundary c))
    (hF : F.radial = RadialRegistration.factor S.core b) (hZ : F.regular = Z)
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) :
    let R := newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S b F hF p o)
    let e := D.background F p o
    NewtonTrialFits e D.S D.δ (fun z _ =>
      NewtonTrialExit R e (lateShear c) completedSectors whiteBasis z) := by
  intro R e
  let ops := RadialRegistration.operating S.core o
  let R₀ := Canonical.RadialProduct.assemble S.low U b.mass b.above b.outside b.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hF)
  have cost : NewtonDyadResidual c completedSectors R.upper.fit.flat R.pulse.apply
      (c.mass * S.blocks.a) (P.rows S.design) weight :=
    newton_full_dyad_residual R₀ T completedSectors rfl hFlat
      (fun i => (P.support S.design i).1) (P.spatial S.design) (EinsteinStages.small c)
      (fun i => (P.support S.design i).2.mono (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))) weight
  subst Z
  intro a q f E hc
  filter_upwards [wait a q f E hc,
    newton_rays_entrance (x := QG.Scalar.Integration.finalCut F p o) D.e D.linearizes a q f E D.entranceSize]
    with y test entry ha ht z g hz _
  exact NewtonBandWait.exit cost whiteBasis (test ha ht z g hz (entry.2.2 z g hz))

end QG.Scalar.Laboratory
