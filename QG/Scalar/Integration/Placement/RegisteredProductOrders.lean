import QG.Scalar.Integration.Emission.RegisteredSignedWait
import QG.Scalar.Integration.Placement.RegisteredPlacedInverse
import QG.Scalar.Integration.ClockLines.RegisteredPlacedBins
import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell

/-! Simultaneous maximal graphs on the two installed plans. The same
clock projection supplies both the compensating placed band for the
sharp inverse and the number cutoff for all fourteen products. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel
open ScalarModel.BH Witness Boson QG.Approximation
open RegisteredClockBlocks (ActiveBins ofClock placedBand)
open RegisteredEmission (PhysicalTuples AllDepths)
open RegisteredHead (OnStrips)
open QG.Scalar.Microscopic.RadialEmissionBank (completion)
open Scattering.RadialRegistration (Calibrated)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ K : ℝ} {axes : WeightedAxes} {m k : ℕ → ℕ}

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
set_option quotPrecheck false in
local notation "π₀" => (elementaryBoundary c).boundary.fock
local notation "A₀" => completedSectors.jointEnergy c.hbar 1

/-- Uniform at each real order. The joint powers before the two
registrations, the full products and the relative change all refer
to the original sectors on the completed space. -/
structure RegisteredProductOrders (F : FactorFamily (elementaryBoundary c)) : Prop where
  numbers : ∀ U ∈ [F.particle.map, F.radial.map, F.regular.map, F.placement.map,
    F.binding.map, F.clockRotation.map, F.occupied.map, F.emission.map,
    F.spectral.map, F.finalMap.map, F.stopped.map, F.relative.map,
    F.finalMap.map.trans F.spectral.map, F.stopped.map.trans F.spectral.map],
    JointOrders π₀ U
  relative : ∀ q, 0 ≤ q → PowerOrderOn E F.relative.map univ (lateInverseOrder q) q ∧
    PowerOrderOn E F.relative.map.symm univ (lateInverseOrder q) q
  late : ∀ q : ℝ, 0 ≤ q →
    PowerOrderOn A₀ (finalLateMap F) univ (5*q) q ∧
    PowerOrderOn A₀ (stoppedLateMap F) univ (5*q) q ∧
    PowerOrderOn A₀ (finalLateMap F).symm univ (25/3*q) q ∧
    PowerOrderOn A₀ (stoppedLateMap F).symm univ (25/3*q) q ∧
    PowerOrderOn A₀ F.relative.map univ (25/3*q) q ∧
    PowerOrderOn A₀ F.relative.map.symm univ (25/3*q) q

private theorem spectral_orders {F : FactorFamily (elementaryBoundary c)}
    (h : RegisteredProductOrders F) :
    JointOrders π₀ (F.finalMap.map.trans F.spectral.map) ∧
    JointOrders π₀ (F.stopped.map.trans F.spectral.map) := by
  constructor <;> apply h.numbers <;>
    simp only [List.mem_cons, eq_self, true_or, or_true]

namespace RegisteredOpeningColumns

variable {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "F" => L.family H P
local notation "V" => P.placement.map

variable (p : CutPlan (L.family H P).finalLaws axes m) (q : CutPlan (L.family H P).stopLaws axes k)
    (o s : OperatingData completedHilbert)

local notation "X" => finalCut F p o
local notation "Y" => stoppedCut F q s

theorem productOrders (g : RegisteredLateGrowth F)
    (hg : CompletionGrowth E (completion L.bank))
    (tuples : PhysicalTuples X₀ C N L.generators.generators) (depths : AllDepths C K N)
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
  obtain ⟨T, hT, hc⟩ := carrier.number head
  have prod : RegisteredProductOrders F := by
    refine ⟨L.familyNumber H P g hT hc tuples depths cal hZ hV,
      fun _ ht => g.relative_powers ht, ?_⟩
    intro t ht
    have h := L.jointPowers H P g hT hc tuples depths ht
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

end RegisteredOpeningColumns

end QG.Scalar.Integration
