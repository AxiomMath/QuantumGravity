import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Integration.Splitting.RegisteredOuterWord
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinWait
import QG.Scalar.Laboratory.NewtonMomentumWick
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftWait
import QG.Scalar.Laboratory.Paths.PathMarked
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledEinsteinTrial

/-! The Newton measurement on the given marked installation and outer word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredClockBlocks (ofClock)
open RegisteredSplitting
open RegisteredEmission (AllDepths PolygonCopies)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The opening floor works for every marked registration of the given
Einstein trial and ordered product. The Wick and waiting tests are taken
on the two colour factors, before the three soft factors. -/
theorem eventually_newton_on_marked {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    {a j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows) (hη : 0 ≤ η)
    {β widths : ℕ → ℝ} {C : ℝ} (P₀ : EinsteinStages S.fit.region β widths C)
    (G : TrialShellBounds S.core.fullSignedRealization.F.energy (P₀.rows S.design)
      (c.mass * S.blocks.a) (24 * (c.mass / 4800) / c.mass))
    (T : RegisteredShellFineTrial (d := S.design)
      (V := physicalReserveData S.core.fullSignedRealization S.blocks
        (trialPhysicalLogCutoff c) S.reserve) S.fit.region G)
    (hT : S.fit.flat = T.joint) (controls : P₀.controls)
    (hC : 0 < C) (hβ : Tendsto β atTop atTop)
    (hCost : ∀ᶠ r in atTop, newtonWickCost c S.blocks.a β widths (S.design.windows.stage r) ≤ r) :
    let j := Barriers.threshold c (D.e.bound * D.e.small)
    ∀ᶠ N : ℕ in atTop,
      ∀ (U₀ Ug Sa Ss Rc : FactorMap (elementaryBoundary c)) {B₀ price : ℝ},
      0 < B₀ → OuterBands c B₀ price (outerWord U₀ Ug Sa Ss Rc).map →
      NewtonSoftAction c completedSectors ((Sa.map.trans Ss.map).symm.trans Rc.map.symm) →
      let Q := outerWord U₀ Ug Sa Ss Rc
      let Zg := (Z.regular (U₀.inverse.trans Ug)).map
      ∀ {τ C₀ K : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {table : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : RegisteredReserveInputs (.marked table)}
      (M : Opening O) (H : M.Bounds) (V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants),
      let P := calibratedPrincipal S cal b (Z.regular Q) V
      let F := M.family H P
      let p := (registeredPlans F m k).1
      let o := operating S F ps grants .final
      let X := finalCut F p o
      let f := registeredFactors F p o
      let w := D.field F p o
      let R := newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S b F rfl p o)
      17 ≤ K → AllDepths C₀ K N → PolygonCopies M.generators C₀ N →
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁), N ≤ d.s.floor →
      (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      ∀ (E : FieldPrincipalEnclosure d), j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported (elementaryInputs c).witness u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      PowerOrderOn (elementaryBoundary c).boundary.fock.energy V.map univ (1/2) (1/2) →
      PowerOrderOn (elementaryBoundary c).boundary.fock.energy V.map.symm univ 1 (5/6) →
      R.upper.fit.flat = T.joint ∧ NewtonLowSquare (D.factors F p o) completedSectors j ∧
      PathUpperCore (D.final F p o) ∧ PathFirstInverse (D.final F p o) ∧
      (NewtonMomentumWick S.design P₀ completedSectors Zg (QG.Geometry.einsteinChart c).energy →
        (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
        (NewtonTrialFits D.e D.S D.δ (fun z _ t =>
          NewtonBandWait (lateShear c) completedSectors Zg (c.mass * S.blocks.a)
            (P₀.rows S.design) z (D.e.flow (energyData c z) t) t .joint) →
          MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G)) := by
  intro j
  filter_upwards [eventually_gateLimits_marked_energy D S cal b Z hη] with N marked
  intro U₀ Ug Sa Ss Rc B₀ price hB hBand soft Q Zg
  have mapEq : (Z.regular Q).map = Zg.trans ((Sa.map.trans Ss.map).symm.trans Rc.map.symm) :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hFlat : U.fit.flat = T.joint := by rw [hU, hT]
  have hQ := RegisteredSplitting.affine (x := base c) (U := Q.map.symm)
    (le_max_left 1 price) hBand.inverse.affine zero_le_one
  intro τ C₀ K sched table O M H V m k ps grants P F p o X f w R hK depths copies
    J₁ d floor carrier head E threshold high place reverse
  obtain ⟨low, upper, inv, applyTrial⟩ := marked M H Q V m k ps grants hK depths copies
    d floor carrier head E threshold high (le_max_left 1 price) hBand.affine
    (half_pos hB) (fun v hv => (hBand.low v hv).1) hQ place reverse
  have fit : R.upper.fit.flat = T.joint := hFlat
  refine ⟨fit, low, upper, inv, fun wick => ?_⟩
  have dyads : NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy (Z.regular Q).map
      completedSectors (c.mass * S.blocks.a) (P₀.rows S.design) := by
    rw [mapEq]
    exact NewtonMomentumColumns.dyads_trans S.design rfl controls hC hβ G
      (NewtonMomentumWick.columns S.design rfl hCost G wick) soft
  obtain ⟨_, trial⟩ := newton_selected_dyads S P₀ T hT hU b (Z.regular Q) dyads D F rfl rfl p o
  obtain ⟨gates, finish⟩ := applyTrial trial
  refine ⟨gates, fun wait => ?_⟩
  have flight : NewtonTrialFits (D.background F p o) D.S D.δ (fun z _ =>
      NewtonTrialExit R (D.background F p o) (lateShear c) completedSectors whiteBasis z) := by
    refine newton_einstein_wait S P₀ T b hFlat D (Z.regular Q) (weight := .joint) ?_ F rfl rfl p o
    intro a q f E hc
    filter_upwards [wait a q f E hc] with y test hPos ht z g hz entry
    rw [mapEq]
    exact (test hPos ht z g hz entry).trans soft
  have result := finish flight
  exact ⟨result.1, result.2.1, result⟩

end QG.Scalar.Integration.Marked
