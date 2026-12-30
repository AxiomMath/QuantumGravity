import QG.Scalar.Integration.Placement.RegisteredMovingReserve
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFixedSeparation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

/-! Physical chain and occupied-head tests on the same registered reserve. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson Approximation Canonical

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
    {j : ℕ} {C τ : ℝ}

local notation "x₀" => finalCut F p o
local notation "f₀" => registeredFactors F p o

/-- Select the stronger reserve with its original fixed rows and retain the vacancy
separation data used in the later chain construction. -/
def registeredReserveOfPhysicalRows
    (rows : QG.Scalar.Binding.BindingReserveInputs.Data x₀ QG.Scalar.Binding.radiusCalibration j C τ)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048)) :
    RegisteredMovingReserve F p o j C τ :=
  ⟨rows.supply, rows.charts, rows.enclosure, hC, hτ⟩

/-- The two physical chains furnish the common boundary factor at the already selected
floor. The ordinary graph bounds are independent of the true-energy price on the eventual
final fit. -/
def registeredBindingFactorOfPhysicalRows
    (rows : QG.Scalar.Binding.BindingReserveInputs.Data x₀ QG.Scalar.Binding.radiusCalibration j C τ) :
    FactorMap (elementaryBoundary c) :=
  ⟨rows.binding rows.physicalSymmetries, rows.equivariant,
    (QG.Scalar.Binding.BindingReserveGraph.physical_graph rows).1,
    (QG.Scalar.Binding.BindingReserveGraph.physical_graph rows).2⟩

/-- The selected binding factor is the identity on the exact low-number
cut shared by both registrations. -/
theorem registeredBindingFactorOfPhysicalRows_low
    (rows : QG.Scalar.Binding.BindingReserveInputs.Data x₀ QG.Scalar.Binding.radiusCalibration j C τ)
    (v : completedHilbert.E) :
    (registeredBindingFactorOfPhysicalRows rows).map
        ((elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v) =
      (elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v :=
  (QG.Scalar.Binding.BindingReserveGraph.fixes_lowNumber
    (QG.Scalar.Binding.BindingPhysicalChains.inputs rows.fixed rows.physicalSymmetries rows.headApart) v).1

set_option maxHeartbeats 1000000 in
/-- The two physical head tests imply that the installed occupied map
fixes the entire fixed source. Emission and the forward clock rotation
on that source then identify the final and stopped maps there. The
canonical bin tests are supplied by the physical binding chains. -/
def registeredBindingDataOfPhysicalHeads
    (rows : QG.Scalar.Binding.BindingReserveInputs.Data x₀ QG.Scalar.Binding.radiusCalibration j C τ)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    {oldHead lateHead : ℕ → Op completedHilbert} {bound : ℕ → ℝ}
    (A : QG.Scalar.Binding.MovingPhysicalInstallation.Data QG.Scalar.Binding.radiusCalibration oldHead lateHead bound)
    (hOccupied : QG.Scalar.Binding.MovingCompletion.unitary A.completion = (f₀).occupied)
    (hOld : ∀ n v, rows.fixed.fixed (oldHead n v) = 0)
    (hLate : ∀ n v, rows.fixed.fixed (lateHead n v) = 0)
    (hEmission : ∀ v, F.emission.map (rows.fixed.fixed v) = rows.fixed.fixed v)
    (hClock : ∀ v, F.clockRotation.map (rows.fixed.fixed v) = rows.fixed.fixed v)
    (hBinding : (f₀).binding = (registeredBindingFactorOfPhysicalRows rows).map)
    (hGraph : QG.Scalar.Binding.BindingTrueGraph.OrdinaryDefect x₀ rows.fixed.fixed
      (QG.Scalar.Binding.FixedCompression.spectrum rows.fixed) (unitaryOp (f₀).binding)
      (((f₀).placement.trans (f₀).regular).trans (f₀).radial)) :
    (registeredReserveOfPhysicalRows rows hC hτ).BindingData := by
  let chains := QG.Scalar.Binding.BindingPhysicalChains.inputs rows.fixed rows.physicalSymmetries rows.headApart
  have hOwn (v : completedHilbert.E) : (f₀).occupied (rows.fixed.fixed v) = rows.fixed.fixed v := by
    rw [← hOccupied]
    exact QG.Scalar.Binding.MovingFixedSeparation.occupied_fixes_fixed rows A hOld hLate v
  refine ⟨chains, hBinding, fun v => ⟨hOwn v, ?_⟩,
    QG.Scalar.Binding.BindingPhysicalChains.exactBinSupport rows.fixed rows.physicalSymmetries rows.headApart, hGraph⟩
  let u := rows.fixed.fixed v
  have hRot : F.clockRotation.map.symm u = u := F.clockRotation.map.symm_apply_eq.mpr (hClock v).symm
  change F.particle.map (F.regular.map (F.placement.map (F.binding.map
    (F.clockRotation.map.symm ((f₀).occupied (F.emission.map u)))))) =
    F.particle.map (F.regular.map (F.placement.map (F.binding.map ((f₀).occupied u))))
  rw [show F.emission.map u = u from hEmission v, show (f₀).occupied u = u from hOwn v, hRot]

end QG.Scalar.Integration
