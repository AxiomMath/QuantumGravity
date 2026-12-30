import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RegisteredBindingSelection
import QG.Scalar.Integration.Placement.RegisteredEightMaps

/-! The true-energy reserve for the selected eight maps. The emission
and moving heads are the heads selected before either registration. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open Filter ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open QG.Scalar.Binding.PhysicalBindingFactor (rows registered_binding)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "x₀" => finalCut F p o

/-- The remaining two high-strip identities are on the principal maps. The radial
comparison then gives the true-energy bound and installation on the very same rows. -/
theorem binding {packets : Packets x₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data packets collision (registeredFactors F p o))
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → P.placement.map v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → P.regular.map v = v) :
    Nonempty (registeredReserveOfPhysicalRows (rows D F p o) hC hτ).BindingData :=
  registered_binding D F p o R hC hτ rfl (fun v => (O.occupied_fixed v).1)
    (fun v => (L.clock_fixed P v).1) (fun v => (L.emission_fixed v).1) hPlace hReg

end QG.Scalar.Integration.RegisteredOpeningColumns
