import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RegisteredBindingChains
import QG.Scalar.Integration.Placement.RegisteredBindingHeads

/-! The two original binding chains, true-price comparison and product
on the same reserve, after registration of the other factors. -/

noncomputable section

namespace QG.Scalar.Binding.PhysicalBindingFactor

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation QG.Recognition
open BindingReserveInputs (Data)
open BindingVacancyBanks (assignedVacancy)

variable {c : Constants} {j : ℕ} {C τ : ℝ}
variable (D : Data (elementaryInputs c).witness radiusCalibration j C τ)
variable {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c))
  (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o
local notation "f₀" => QG.Scalar.Integration.registeredFactors F plan o

set_option maxHeartbeats 1600000 in
/-- The binding factor and moving cells can be selected before the cut.
The three fixed-space identities refer to that original fixed source.
The radial comparison uses only the two high-vacancy identities. -/
theorem registered_binding {packets : Packets x₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data packets collision f₀)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    (hBinding : F.binding.map = (bind D).map)
    (hOwn : ∀ v, F.occupied.map (D.fixed.fixed v) = D.fixed.fixed v)
    (hClock : ∀ v, F.clockRotation.map (D.fixed.fixed v) = D.fixed.fixed v)
    (hEmission : ∀ v, F.emission.map (D.fixed.fixed v) = D.fixed.fixed v)
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → F.placement.map v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → F.regular.map v = v) :
    Nonempty (QG.Scalar.Integration.registeredReserveOfPhysicalRows (rows D F plan o) hC hτ).BindingData := by
  obtain ⟨A, ha, hs⟩ := exists_registered_chains D F plan o
  have hb : (f₀).binding = BindingChainAssembly.unitary A := hBinding.trans ha
  refine ⟨⟨A, hb, ?_, hs, BindingUpper.ordinaryDefect R A hb hPlace hReg⟩⟩
  apply BindingChainAssembly.unmoved_of_factors (G := (rows D F plan o).fixed)
  · rw [same_fixed]
    exact hOwn
  · rw [same_fixed]
    exact hClock
  · rw [same_fixed]
    exact hEmission

end QG.Scalar.Binding.PhysicalBindingFactor
