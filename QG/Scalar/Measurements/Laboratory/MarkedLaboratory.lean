import QG.Scalar.Measurements.Laboratory.MotionFactor
import QG.Scalar.Measurements.Laboratory.ProjectionLate
import QG.Scalar.Measurements.Laboratory.MarkedJoint
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! The actual laboratory installation on the smaller chart. The clock and occupied data
here are for the placement after the laboratory is inserted. They pay for both signed
orders and all late-map identities. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Witness Boson QG.Scalar.Integration QG.Approximation Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open RegisteredClockBlocks (ofClock ActiveBins)
open RegisteredHead (OnStrips)
open RegisteredEmission (PolygonCopies AllDepths)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {P₁ P₂ : ℕ → JointPrice} (Y : ElementaryPlan c P₁ P₂)

/-- The four statements required to run the preselected calendar. -/
structure ElementaryPlan.Installed (r : Registration c) : Prop where
  orders : RegisteredCutOrders r.x
  prices : ∀ᶠ k in atTop, r.priced (P₁ k) (P₂ k)
  fit : Y.fit r
  fixed : Y.fixed r

namespace ElementaryPlan.Installed

variable {Y} {r : Registration c} (h : Y.Installed r)

def placement : (Y.stages r h.orders h.prices).Placement :=
  Y.placement r h.orders h.prices h.fit h.fixed

theorem delivery : h.placement.experiment.delivered := h.placement.delivered

theorem laboratory (rows : ∃ B ≥ (0 : ℝ), SplitSupply r.x smoothing B) :
    Canonical.Laboratory r.field ∧ ∀ rule, h.placement.experiment.access rule →
      Canonical.NativeLab.Laboratory r.field rule :=
  Y.conclusions r h.orders h.prices h.fit h.fixed rows

end ElementaryPlan.Installed

abbrev registered {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert) : Registration c :=
  ⟨r₀, cap, horizon, D, axes, m, F, p, o⟩

namespace ElementaryPlan

variable {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    (s : ∀ j, Y.start ≤ j → Bins S.mesh j)
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "V" => V₀.trans (Y.factor s)
local notation "P" => calibratedPrincipal S cal b (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "o" => operating S F ps G
local notation "X" => finalCut F p (o CalibrationFit.final)
local notation "f" => registeredFactors F p (o CalibrationFit.final)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "π₀" => completedSectors.fock c.hbar

/-- Choose the plan by selected_plan, then take the reserve floor in
eventually_labFixes. The pre-existing placement only needs to exclude
the ordinary labelled inputs, as in old_fixes. -/
theorem marked {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (plan : Prepriced c V₀.map
      ((Z.regular Q).map.trans (RadialRegistration.factor S.core b).map) P₁ P₂)
    (leave : ∀ j v, V₀.map (Y.cut j v) = Y.cut j v)
    {C₀ K : ℝ} (late : LabFixes c C₀ N) (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (hn : 5 * ((floor N : ℝ) + 1/2)^4 ≤ r N)
    (copies : PolygonCopies L.generators C₀ N)
    {J₀ : ℝ} (d : Canonical.BH.HighClock X f J₀) (hf : N ≤ d.s.floor)
    {bins : Canonical.ClockEntry.Bins} (active : ActiveBins d bins)
    (carrier : (ofClock F p (o .final) d).OnCarrier V)
    (head : O.Q = (ofClock F p (o .final) d).Q (V).map)
    (strips : OnStrips (base c) N V₀.map)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v → V₀.map v = v)
    (hQ : JointOrders π₀ Q.map) (hV₀ : JointOrders π₀ V₀.map)
    {B₀ K₀ : ℝ} (outer : RegisteredSplitting.OuterBands c B₀ K₀ Q.map)
    (place : ∀ t, 0 < t → PowerOrderOn E V₀.map univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V₀.map.symm univ (t+η) t) :
    Y.Installed (registered D F p (o .final)) := by
  have hSwap := Y.motion_swap s
  obtain ⟨hV,hPlace,hReverse⟩ := hSwap.placementOrders hV₀ place reverse
  have hs : OnStrips (base c) N (V).map := strips.trans (Y.motion_strips s N)
  have hr (j : ℕ) (v : (base c).H.E)
      (hv : (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v) : (V).map v = v :=
    (congrArg (Y.motion s) (radial j v hv)).trans (Y.motion_emission s (true,j) 0 v hv)
  have ho := (L.selectedOrders S cal b Z Q V H m k ps G D hK depths hn copies d hf
    active carrier head hs hr hQ hV (le_max_left 1 K₀) (le_max_left 1 K₀)
    outer.affine outer.inverse.affine hPlace hReverse).2.1
  have hLate := marked_jointGrowth L H P p (o .final) hK depths hn copies d carrier head
  let R := registered D F p (o .final)
  let A₀ := (Z.regular Q).map.trans (RadialRegistration.factor S.core b).map
  refine ⟨ho, plan Y R (Y.motion s) hSwap rfl rfl hLate.1 hLate.2,
    Y.motion_fit s R V₀.map A₀ rfl rfl (.of_forall leave) (selected_cells S b Z Q outer), ?_⟩
  filter_upwards [eventually_ge_atTop Y.start] with j hj
  have fixed := late L H P (carrier.hard head) copies.tuples (Y.ready j hj).1.1 (Y.tests hj).1
  exact ⟨fun v => (fixed v).1, fun v => (fixed v).2.1, fun v => (fixed v).2.2.1,
    fun v => (fixed v).2.2.2⟩

end ElementaryPlan
end QG.Scalar.Measurements.Laboratory
