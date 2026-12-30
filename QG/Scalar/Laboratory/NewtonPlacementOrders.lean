import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Laboratory.NewtonPlacementBounds

/-! The ordered placement, regular and radial maps control the graphs of the final cut. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation QG.Spectral Fields QG.Scalar.Integration
open Scattering RegisteredSplitting RegisteredNearby

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

open private powerOrder_trans physicalInverseOrder from QG.Scalar.Integration.Placement.RelativeOrders
open private physical_forward from QG.Scalar.Integration.Placement.RegisteredLatePowers

private theorem placement_bounds_iff {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (bnd : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    (hz : F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) :
    NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map)
      (Barriers.threshold c (D.e.bound * D.e.small)) ↔
    RegisteredCutOrders (D.final F p o) ∧
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) := by
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let x := D.final F p o
  let f := D.factors F p o
  let placement := (finalLateMap F).trans F.placement.map
  let tail := F.regular.map.trans F.radial.map
  let ops := RadialRegistration.operating S.core o
  have installed := RadialRegistration.install S.core bnd S.ceilings S.separation S.deflection F hr p o
  obtain ⟨R, ends⟩ := installed.radial
  have radial (q : ℝ) (hq : 0 ≤ q) := registeredRadialProduct_power F p ops R (ends false) hq
  have regular (q : ℝ) (hq : 0 ≤ q) :
      PowerOrderOn x.F.energy F.regular.map univ q q ∧
        PowerOrderOn x.F.energy F.regular.map.symm univ q q := by
    rw [hz]
    exact Z.regularPowers Q (le_max_left 1 _) (le_max_left 1 _)
      word.bands.affine word.bands.inverse.affine q hq
  have regularJoint : JointOrders x.F F.regular.map := by
    rw [hz]
    exact Z.numberGraphs Q word.joint
  have tailPowers (q : ℝ) (hq : 0 ≤ q) :
      PowerOrderOn x.F.energy tail univ q q ∧ PowerOrderOn x.F.energy tail.symm univ q q :=
    ⟨powerOrder_trans (regular q hq).1 (radial q hq).1,
      powerOrder_trans (radial q hq).2 (regular q hq).2⟩
  have tailJoint : JointOrders x.F tail := regularJoint.compose ⟨installed.powers, installed.inverse⟩
  have assigned : Assigned x f :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  have product : x.J.trans x.energyMap = placement.trans tail := by
    apply LinearIsometryEquiv.ext
    intro v
    rw [assigned.1, assigned.2.1]
    change f.radial (f.particle.symm (f.particle (f.regular (newtonPlacement f v)))) = _
    rw [f.particle.symm_apply_apply]
    rfl
  constructor
  · intro bounds
    refine ⟨⟨?_, ?_, ?_⟩, bounds.square⟩
    · intro q hq
      apply physical_forward (sharpReturn_energy_transport x)
      rw [product]
      exact powerOrder_trans (bounds.forward q hq) (tailPowers q hq).1
    · intro q hq
      have hRaised : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
      apply physicalInverseOrder (sharpReturn_energy_transport x)
      rw [← LinearIsometryEquiv.symm_trans, product]
      exact powerOrder_trans (tailPowers _ hRaised).2 (bounds.inverse q hq)
    · rw [product]
      exact bounds.joint.compose tailJoint
  · rintro ⟨orders, low⟩
    have cancel : (x.J.trans x.energyMap).trans tail.symm = placement := by
      rw [product]
      exact LinearIsometryEquiv.ext fun v => tail.symm_apply_apply (placement v)
    have cancelInverse : tail.trans (x.J.trans x.energyMap).symm = placement.symm :=
      congrArg (fun map : Unitary x.H x.H => map.symm) cancel
    refine ⟨?_, ?_, ?_, low⟩
    · intro q hq
      have forward : PowerOrderOn x.F.energy (x.J.trans x.energyMap) univ q q := by
        obtain ⟨C, hC, bound⟩ := orders.forward q hq
        exact ⟨C, hC, fun v _ w hw =>
          (transportBound (sharpReturn_energy_transport x) q (x.J v) _).mp (bound v w hw)⟩
      change PowerOrderOn x.F.energy placement univ q q
      rw [← cancel]
      exact powerOrder_trans forward (tailPowers q hq).2
    · intro q hq
      have hRaised : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
      have inverse : PowerOrderOn x.F.energy (x.J.trans x.energyMap).symm univ (lateInverseOrder q) q := by
        obtain ⟨C, hC, bound⟩ := orders.inverse q hq
        refine ⟨C, hC, fun v _ w hw => ?_⟩
        have hGraph := (transportPower (sharpReturn_energy_transport x) (lateInverseOrder q)
          (x.energyMap.symm v) (x.energyMap.symm w)).mpr (by simpa only [x.energyMap.apply_symm_apply] using hw)
        change x.F.energy.graphBound q (x.J.symm (x.energyMap.symm v)) (C * ‖w‖)
        simpa only [LinearIsometryEquiv.norm_map] using bound _ _ hGraph
      change PowerOrderOn x.F.energy placement.symm univ (lateInverseOrder q) q
      rw [← cancelInverse]
      exact powerOrder_trans (tailPowers _ hRaised).1 inverse
    · change JointOrders x.F placement
      rw [← cancel]
      exact orders.joint.compose tailJoint.inverse

/-- The inverse graph loses order only in the placement, and the low-square
identity is on the same placement used by the field. -/
theorem newton_placement_orders {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (bnd : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    (hz : F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R))
    (bounds : NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map)
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) :
    RegisteredCutOrders (D.final F p o) ∧
    NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)) :=
  (placement_bounds_iff D S word bnd F hr hz p o).mp bounds

/-- Recover the placement estimates from the registered cut once the regular
and radial factors are removed. -/
theorem newton_placement_bounds_of_orders {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (bnd : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    (hz : F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small))) :
    NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map)
      (Barriers.threshold c (D.e.bound * D.e.small)) :=
  (placement_bounds_iff D S word bnd F hr hz p o).mpr ⟨orders, low⟩

end QG.Scalar.Laboratory
