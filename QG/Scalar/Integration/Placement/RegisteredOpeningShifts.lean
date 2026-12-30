import QG.Scalar.Integration.Placement.RegisteredPhysicalShifts
import QG.Scalar.Integration.Emission.RegisteredAdmittedFraction
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedDepths

/-! The physical generators of the admitted enclosure are automatically
separate from the hard late head at the common floor. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live Table Feed)
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.OccupiedHard (HardFraction)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- This test is chosen before the clock system and both registrations.
It is uniform in the opening, old sections, assigned feed and every
copy generated within the fixed or dyadic width budget. -/
def RegisteredOpeningSeparation (C : ℝ) (N : ℕ) : Prop :=
  ∀ {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    {T : Table Y} {feed : ∀ s : Live Y, Feed radiusCalibration (T.atKey s)} {IZ : Iso x.H x.H}
    (copies : ∀ s : Live Y, Canonical.EmissionSpace.Copies radiusCalibration (T.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ),
    N ≤ Y.clock.s.floor → (∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ))) →
    ∀ {Q : Op x.H}, IsSelfAdjoint Q → (∀ v, HardFraction x (1/20) (Q v)) →
    ∀ d i u, u ∈ QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := T) (feed := feed) copies d i → Q u = 0

theorem eventually_registeredOpeningSeparation (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, RegisteredOpeningSeparation C N := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((RegisteredEmission.eventually_generators_apart radiusCalibration
      (by norm_num : (0:ℝ) < 1/20)).and (hr.eventually
        ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop C)))
  filter_upwards [eventually_ge_atTop M] with N hN
  intro c x f w J barrier Y T feed IZ copies hfloor hC Q hQ hHard d i u hu
  obtain ⟨s, _, hs⟩ := hu
  have h := hM s.val.1 (hN.trans (hfloor.trans s.property.1.1))
  exact h.1 (copies s) rfl s.property.2.1 ((hC s).trans (max_le h.2 le_rfl))
    (feed s).bodies.range.2.2 hQ hHard d u hs

namespace RegisteredOpeningColumns

variable {c : Constants} {N : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "x₀" => finalCut F p o

/-- No earlier-action hypotheses remain for the binding or occupied
maps. The placement tests are on the actual generators and the two
disjoint banks of five- and six-scalar copies. -/
theorem shiftsOfCopies
    (hsep : RegisteredOpeningSeparation C N)
    {w : Field x₀} {J : ℝ} {barrier : Barrier}
    {Y : Canonical.BH.System w (registeredFactors F p o) J barrier} {T : Table Y}
    {feed : ∀ s : Live Y, Feed radiusCalibration (T.atKey s)} {IZ : Iso (x₀).H (x₀).H}
    (copies : ∀ s : Live Y, Canonical.EmissionSpace.Copies radiusCalibration (T.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)
    (hfloor : N ≤ Y.clock.s.floor) (hC : ∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ)))
    (hgen : L.generators.generators = QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := T) (feed := feed) copies)
    (hHard : ∀ j v, HardFraction x₀ (1/20) (O.Q j v))
    (hPlacement : ∀ d i u, u ∈ QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := T) (feed := feed) copies d i → P.placement.map u = u)
    (hRadial : ∀ out i d v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch x₀ (out, i) d).reads v →
      P.placement.map v = v) :
    QG.Scalar.Microscopic.PhysicalClockFactor.ShiftInputs (registeredPhysicalClock (L.clock P) F p o rfl) := by
  refine L.shifts H P p o ?_ hRadial ?_
  · rw [hgen]
    exact hPlacement
  · intro j
    rw [hgen]
    exact hsep (T := T) (feed := feed) copies hfloor hC (O.project j).isSelfAdjoint (hHard j)

end RegisteredOpeningColumns
end QG.Scalar.Integration
