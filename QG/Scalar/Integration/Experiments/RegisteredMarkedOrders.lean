import QG.Scalar.Integration.Experiments.RegisteredMarkedExcess
import QG.Scalar.Integration.Experiments.RegisteredMarkedPlaced
import QG.Scalar.Integration.Placement.RegisteredProductOrders
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! `sp:V:graphs` and slope. One projected clock gives the count bound and the placed-band
comparison. Both cuts use the same completion, including the unused part of the occupied
projection. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation QG.Spectral
open RegisteredClockBlocks (ActiveBins ofClock placedBand)
open RegisteredEmission (PhysicalTuples AllDepths)
open RegisteredHead (OnStrips)
open QG.Scalar.Microscopic.RadialEmissionBank (completion)
open Scattering.RadialRegistration (Calibrated)
open private physicalInverseOrder from QG.Scalar.Integration.Placement.RelativeOrders
open private cancel_principal from QG.Scalar.Integration.Placement.RegisteredPlacedInverse
open private spectral_orders from QG.Scalar.Integration.Placement.RegisteredProductOrders
open private family_number_of_parts from QG.Scalar.Integration.Propagation.RegisteredFamilyPowers

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m k : ℕ → ℕ}

/-- The chart restriction changes neither graph, even for distinct
final and stopped operating records. -/
theorem RegisteredSlab.cutOrders {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {q : CutPlan F.stopLaws axes k}
    {o s : OperatingData completedHilbert}
    (hx : RegisteredCutOrders (finalCut F p o)) (hy : RegisteredCutOrders (stoppedCut F q s)) :
    RegisteredCutOrders (D.final F p o) ∧ RegisteredCutOrders (D.stopped F q s) :=
  ⟨⟨hx.forward, hx.inverse, hx.joint⟩, ⟨hy.forward, hy.inverse, hy.joint⟩⟩

namespace Marked.Opening

variable {N : ℕ} {C₀ K τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O) (H : L.Bounds)
    (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
set_option quotPrecheck false in
local notation "π₀" => (elementaryBoundary c).boundary.fock
local notation "F" => L.family H P
local notation "V" => P.placement.map

variable (p : CutPlan (L.family H P).finalLaws axes m) (q : CutPlan (L.family H P).stopLaws axes k)
    (o s : OperatingData completedHilbert)

local notation "X" => finalCut F p o
local notation "Y" => stoppedCut F q s

theorem sharpInverse (strips : OnStrips X₀ N V)
    (band : QG.Scalar.Binding.MovingShiftGraph.HeadBand X₀ (fun j v => (V) (O.Q j v)) r)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,j) 0).reads v → (V) v = v)
    (hg : CompletionGrowth E (completion L.bank)) {t : ℝ} (ht : 0 ≤ t)
    (hr : PowerOrderOn E P.radial.map.symm univ (lateInverseOrder t) (lateInverseOrder t))
    (hz : PowerOrderOn E P.regular.map.symm univ (lateInverseOrder t) (lateInverseOrder t))
    (hv : PowerOrderOn E (V).symm univ (lateInverseOrder t) t) :
    (∃ M ≥ (0 : ℝ), ∀ u w, Graph ((X).D.energy.power (lateInverseOrder t)) u w →
      (E).graphBound t ((X).J.symm u) (M * ‖w‖)) ∧
    (∃ M ≥ (0 : ℝ), ∀ u w, Graph ((Y).D.energy.power (lateInverseOrder t)) u w →
      (E).graphBound t ((Y).J.symm u) (M * ‖w‖)) := by
  obtain ⟨hf, hs⟩ := L.placed_inverse H P ht hv strips band radial hg
  constructor
  · apply physicalInverseOrder (MapLaws.energyTransport (F).maps)
    exact cancel_principal (F) (finalLateMap F) hr hz hf
  · apply physicalInverseOrder (MapLaws.energyTransport (F).stopMaps)
    exact cancel_principal (F) (stoppedLateMap F) hr hz hs

/-- The two source-shift tests and the calibration are applied before forming the
registered graphs. The charge 5/3 occurs once in each physical inverse, and 25/3 in the six
joint estimates' reverse part. -/
theorem productOrders (hK : 17 ≤ K) (depths : AllDepths C₀ K N)
    (tuples : PhysicalTuples X₀ C₀ N L.generators.generators)
    (shift : CutGrowth.AdmittedCut L.bank L.bank.source.shift.toContinuousLinearMap)
    (adj : CutGrowth.AdmittedCut L.bank L.bank.source.shift.toContinuousLinearMap.adjoint)
    {J : ℝ} (d : Canonical.BH.HighClock X (registeredFactors F p o) J)
    {G : Canonical.ClockEntry.Bins} (bins : ActiveBins d G) (floor : 12 ≤ r d.s.floor)
    (carrier : (ofClock F p o d).OnCarrier P.placement)
    (head : O.Q = (ofClock F p o d).Q V)
    (strips : OnStrips X₀ N V)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,j) 0).reads v → (V) v = v)
    {u : Packets X} {A : CollisionData} {W : Canonical.RadialDelay.Windows} {a : ℝ}
    (cal : Calibrated u A (registeredFactors F p o) W a)
    (hZ : JointOrders π₀ P.regular.map) (hV : JointOrders π₀ V)
    (hz : ∀ t, 0 ≤ t → PowerOrderOn E P.regular.map univ t t ∧
      PowerOrderOn E P.regular.map.symm univ t t)
    (hv : ∀ t, 0 ≤ t → PowerOrderOn E V univ t t ∧
      PowerOrderOn E (V).symm univ (lateInverseOrder t) t) :
    RegisteredProductOrders F ∧ RegisteredCutOrders X ∧ RegisteredCutOrders Y := by
  obtain ⟨g, hg⟩ := L.lateGrowth H P hK depths tuples shift adj
  obtain ⟨b, hb, hc⟩ := carrier.number head
  have fixed := L.count_budget H P hb hc tuples depths
  have prod : RegisteredProductOrders F := by
    refine ⟨?_, fun _ ht => g.relative_powers ht, ?_⟩
    · have late := g.late_number_of_fixed (l := 3) fixed
      apply family_number_of_parts F cal.particle ⟨cal.powers, cal.inverse⟩ hZ hV
      · exact late (F).binding.map List.mem_cons_self
      · exact late (F).clockRotation.map
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact late (F).occupied.map (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact late (F).emission.map
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro t ht
      have h := g.joint_of_fixed (l := 3) fixed ht
      norm_num [show max 5 3 = (5 : ℕ) from rfl] at h
      exact h
  obtain ⟨hX, hY⟩ := spectral_orders prod
  obtain ⟨R, hR⟩ := cal.radial
  have hr (t : ℝ) (ht : 0 ≤ t) := registeredRadialProduct_power F p o R (hR false) ht
  have band := placedBand F p o d bins floor head
  have hf (t : ℝ) (ht : 0 ≤ t) :=
    g.forward p q o s ht (hr _ ht).1 (hz _ ht).1 (hv _ ht).1
  have hi (t : ℝ) (ht : 0 ≤ t) :=
    L.sharpInverse H P p q o s strips band radial hg ht
      (hr _ (by unfold lateInverseOrder; positivity)).2
      (hz _ (by unfold lateInverseOrder; positivity)).2 (hv _ ht).2
  exact ⟨prod, ⟨fun t ht => (hf t ht).1, fun t ht => (hi t ht).1, hX⟩,
    ⟨fun t ht => (hf t ht).2, fun t ht => (hi t ht).2, hY⟩⟩

end Marked.Opening
end QG.Scalar.Integration
