import QG.Scalar.Integration.Placement.RegisteredJointNumber
import QG.Scalar.Integration.Propagation.RegisteredJointPowers
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Scattering.Delay.DelayPulsePowers

/-! A common polynomial price for the two graphs at each requested
order, on each of the eight maps and both registrations. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.DS (jointPowers)
open Scattering (jointPowers_trans)
open private count_budget from QG.Scalar.Integration.Propagation.RegisteredJointPowers
open RegisteredEmission (PhysicalTuples AllDepths)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

abbrev JointOrders {H : Hilbert} {h : ℝ} (π : Fock H h) (U : Unitary H H) : Prop :=
  jointPowers π U ∧ jointPowers π U.symm

namespace JointOrders

variable {H : Hilbert} {h : ℝ} {π : Fock H h} {U V : Unitary H H}

theorem inverse (hu : JointOrders π U) : JointOrders π U.symm := ⟨hu.2, hu.1⟩

theorem compose (hu : JointOrders π U) (hv : JointOrders π V) : JointOrders π (U.trans V) :=
  ⟨jointPowers_trans hu.1 hv.1, jointPowers_trans hv.2 hu.2⟩

end JointOrders

private theorem family_number_of_parts {c : Constants} {b : ElementaryBoundary c}
    (G : FactorFamily b)
    (particle : JointOrders b.boundary.fock G.particle.map)
    (radial : JointOrders b.boundary.fock G.radial.map)
    (regular : JointOrders b.boundary.fock G.regular.map)
    (placement : JointOrders b.boundary.fock G.placement.map)
    (binding : JointOrders b.boundary.fock G.binding.map)
    (rotation : JointOrders b.boundary.fock G.clockRotation.map)
    (occupied : JointOrders b.boundary.fock G.occupied.map)
    (emission : JointOrders b.boundary.fock G.emission.map) :
    ∀ U ∈ [G.particle.map, G.radial.map, G.regular.map, G.placement.map,
      G.binding.map, G.clockRotation.map, G.occupied.map, G.emission.map,
      G.spectral.map, G.finalMap.map, G.stopped.map, G.relative.map,
      G.finalMap.map.trans G.spectral.map, G.stopped.map.trans G.spectral.map],
      JointOrders b.boundary.fock U := by
  have spectral : JointOrders b.boundary.fock G.spectral.map := particle.inverse.compose radial
  have stop : JointOrders b.boundary.fock G.stopped.map :=
    (((occupied.compose binding).compose placement).compose regular).compose particle
  have final : JointOrders b.boundary.fock G.finalMap.map :=
    (((((emission.compose occupied).compose rotation.inverse).compose binding).compose
      placement).compose regular).compose particle
  have relative : JointOrders b.boundary.fock G.relative.map :=
    ((occupied.compose rotation).compose occupied.inverse).compose emission.inverse
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact particle
  · exact radial
  · exact regular
  · exact placement
  · exact binding
  · exact rotation
  · exact occupied
  · exact emission
  · exact spectral
  · exact final
  · exact stop
  · exact relative
  · exact final.compose spectral
  · exact stop.compose spectral

variable {c : Constants} {N l : ℕ} {C τ T R : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "F" => L.family H P
set_option quotPrecheck false in
local notation "π₀" => (elementaryBoundary c).boundary.fock

theorem RegisteredLateGrowth.late_number_of_fixed {G : FactorFamily (elementaryBoundary c)}
    (g : RegisteredLateGrowth G) (fixed : FixesExcess G (max 5 l)) :
    ∀ U ∈ [(G).binding.map, (G).occupied.map, (G).clockRotation.map, (G).emission.map],
      JointOrders π₀ U := by
  obtain ⟨K, hK, hfix⟩ := fixed
  have hm : 1 ≤ max 5 l := (by decide : 1 ≤ 5).trans (le_max_left _ _)
  intro U hU
  have hf (v : completedHilbert.E) (hv : ExcessCount X (max 5 l) K v) : U v = v := by
    obtain ⟨b, o, r, e⟩ := hfix v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · exact b
    · exact o
    · exact r
    · exact e
  obtain ⟨fwd, inv⟩ := g.individual U hU
  exact ⟨CutGrowth.number (x := X) fwd (by norm_num) hm hK hf,
    CutGrowth.number (x := X) inv (by norm_num) hm hK
      (fun v hv => U.symm_apply_eq.mpr (hf v hv).symm)⟩

theorem RegisteredOpeningColumns.lateNumber (g : RegisteredLateGrowth F)
    (ht : 0 ≤ T) (hc : ∀ j v, (X).F.number.P (Iic (T * r j ^ l)) (O.Q j v) = O.Q j v)
    (tuples : PhysicalTuples X C N L.generators.generators) (h : AllDepths C R N) :
    ∀ U ∈ [(F).binding.map, (F).occupied.map, (F).clockRotation.map, (F).emission.map],
      JointOrders π₀ U := by
  exact g.late_number_of_fixed (count_budget L H P ht hc tuples h)

/-- Use the two bounds in the calibrated registration and the two bounds on each regular
and placement map. This includes the actual products in the free chart after the two
spectral identifications. -/
theorem RegisteredOpeningColumns.familyNumber (g : RegisteredLateGrowth F)
    (ht : 0 ≤ T) (hc : ∀ j v, (X).F.number.P (Iic (T * r j ^ l)) (O.Q j v) = O.Q j v)
    (tuples : PhysicalTuples X C N L.generators.generators) (h : AllDepths C R N)
    {axes : WeightedAxes} {m : ℕ → ℕ} {p : CutPlan (F).finalLaws axes m}
    {o : OperatingData completedHilbert}
    {q : Packets (finalCut F p o)} {A : CollisionData} {W : Canonical.RadialDelay.Windows} {a : ℝ}
    (cal : Scattering.RadialRegistration.Calibrated q A (registeredFactors F p o) W a)
    (hZ : JointOrders π₀ P.regular.map) (hV : JointOrders π₀ P.placement.map) :
    ∀ U ∈ [P.particle.map, P.radial.map, P.regular.map, P.placement.map,
      (F).binding.map, (F).clockRotation.map, (F).occupied.map, (F).emission.map,
      (F).spectral.map, (F).finalMap.map, (F).stopped.map, (F).relative.map,
      (F).finalMap.map.trans (F).spectral.map, (F).stopped.map.trans (F).spectral.map],
      JointOrders π₀ U := by
  have late := L.lateNumber H P g ht hc tuples h
  have binding := late (F).binding.map List.mem_cons_self
  have occupied := late (F).occupied.map (List.mem_cons_of_mem _ List.mem_cons_self)
  have rotation := late (F).clockRotation.map
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have emission := late (F).emission.map
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have particle : JointOrders π₀ P.particle.map := cal.particle
  have radial : JointOrders π₀ P.radial.map := ⟨cal.powers, cal.inverse⟩
  exact family_number_of_parts F particle radial hZ hV binding rotation occupied emission

end QG.Scalar.Integration
