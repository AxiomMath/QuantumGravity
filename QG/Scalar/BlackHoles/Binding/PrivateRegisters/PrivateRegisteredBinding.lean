import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRegistered
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RegisteredBindingChains

/-! The fixed compression, its two installed chains and the full
localized reserve on the common registered carrier. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateRegistered

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation QG.Recognition
open PrivateSchedule (Schedule)
open PrivateBinding (Table bind)
open BindingVacancyBanks (assignedVacancy)
open QG.Canonical.BindingRanges (Binding)

variable {c : Constants} {j : ℕ} {τ : ℝ}
    {S : Schedule (elementaryInputs c).witness radiusCalibration τ}
    (D : Table S j)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o
local notation "f₀" => QG.Scalar.Integration.registeredFactors F plan o
local notation "T" => table D F plan o

theorem registered_chains :
    ∃ A : BindingChainAssembly.Inputs (T).fixed,
      (bind D).map = BindingChainAssembly.unitary A ∧
      BindingCompletionGraph.ExactBinSupport (T).fixed A.head :=
  PhysicalBindingFactor.register_chains F plan o D.fixed D.chains D.exact
    (T).fixed (same_moving D F plan o)

def chains : BindingChainAssembly.Inputs (T).fixed :=
  (registered_chains D F plan o).choose

theorem installed (hBinding : F.binding.map = (bind D).map) :
    (f₀).binding = BindingChainAssembly.unitary (chains D F plan o) :=
  hBinding.trans (registered_chains D F plan o).choose_spec.1

theorem bins :
    BindingCompletionGraph.ExactBinSupport (T).fixed (chains D F plan o).head :=
  (registered_chains D F plan o).choose_spec.2

variable (hOwn : ∀ v, F.occupied.map (D.fixed.fixed v) = D.fixed.fixed v)
    (hClock : ∀ v, F.clockRotation.map (D.fixed.fixed v) = D.fixed.fixed v)
    (hEmission : ∀ v, F.emission.map (D.fixed.fixed v) = D.fixed.fixed v)

include hOwn hClock hEmission in
theorem unmoved (v : completedHilbert.E) :
    (f₀).occupied ((T).fixed.fixed v) = (T).fixed.fixed v ∧
      (f₀).finalMap ((T).fixed.fixed v) = (f₀).stopped ((T).fixed.fixed v) := by
  refine BindingChainAssembly.unmoved_of_factors (G := (T).fixed) ?_ ?_ ?_ v
  · rw [same_fixed]
    exact hOwn
  · rw [same_fixed]
    exact hClock
  · rw [same_fixed]
    exact hEmission

set_option maxHeartbeats 1400000

include hOwn hClock hEmission in
/-- The error is uniform on every spectral bin of the same fixed
source selected before the other maps. -/
theorem rapid {packets : Packets x₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data packets collision f₀)
    (hBinding : F.binding.map = (bind D).map)
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → (f₀).placement v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → (f₀).regular v = v) :
    RapidFixedPriceGraph x₀ (T).fixed.fixed (FixedCompression.spectrum (T).fixed) := by
  have hmap : (x₀).energyMap = (f₀).particle.symm.trans (f₀).radial := rfl
  have hf := installed D F plan o hBinding
  have hd := BindingUpper.ordinaryDefect R (chains D F plan o) hf hPlace hReg
  refine BindingInstallation.rapid (f := f₀) (chains D F plan o) hf rfl
    (unmoved D F plan o hOwn hClock hEmission) (bins D F plan o) ?_
  exact (BindingTrueGraph.rapid_factors_iff x₀ f₀ hmap (T).fixed.fixed
    (FixedCompression.spectrum (T).fixed) (unitaryOp (f₀).binding)).mpr hd

/-- The two canonical witnesses use one completion of the physical
table and exactly the marked schedule chosen on the elementary rows. -/
def install {packets : Packets x₀} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data packets collision f₀)
    (hBinding : F.binding.map = (bind D).map)
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → (f₀).placement v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy x₀ i row 0).reads v → (f₀).regular v = v) :
    Σ K : FixedCompression.Completion (T).fixed f₀,
      let M := FixedCompression.assignment (T).fixed K
      Binding M × QG.Canonical.MovingProduct.Product M :=
  let hf := installed D F plan o hBinding
  let hu := unmoved D F plan o hOwn hClock hEmission
  let hr := rapid D F plan o hOwn hClock hEmission R hBinding hPlace hReg
  let K := BindingChainAssembly.completion (f := f₀) (chains D F plan o) hf hu hr
  ⟨K, BindingChainAssembly.assemble (f := f₀) (chains D F plan o) hf hu hr,
    PrivateMovingProduct.assignedProduct (schedule F plan o S) (T).start (T).energy K⟩

end QG.Scalar.Binding.PrivateRegistered
