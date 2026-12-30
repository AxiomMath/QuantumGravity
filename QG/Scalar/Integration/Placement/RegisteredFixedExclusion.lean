import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RegisteredBindingChains

/-! Pay the fixed-row exclusion once on the elementary carrier. The
threshold must precede the occupied map and both choices of cut. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.PhysicalBindingFactor (rows same_fixed)
open QG.Scalar.Binding.OccupiedHard (HardFraction eventually_fixed_zero)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C τ : ℝ}

def RegisteredFixedExclusion (c : Constants) (N : ℕ) : Prop :=
  ∀ {C τ : ℝ} (D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness
      radiusCalibration N C τ) {v : completedHilbert.E},
    HardFraction (elementaryInputs c).witness (1/20) v → D.fixed.fixed v = 0

theorem eventually_registeredFixedExclusion (c : Constants) :
    ∀ᶠ N in atTop, RegisteredFixedExclusion c N := by
  obtain ⟨n, hn⟩ := eventually_fixed_zero (x := (elementaryInputs c).witness)
    radiusCalibration (show (0:ℝ) < 1/20 by norm_num)
  exact (eventually_ge_atTop n).mono fun N hN => hn N hN

variable (D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration N C τ)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

/-- The original wave coordinates and the preselected fixed projection
are preserved for every registration, even if the plan depends on D. -/
theorem RegisteredFixedExclusion.registered (h : RegisteredFixedExclusion c N)
    {v : completedHilbert.E} (hv : HardFraction (finalCut F p o) (1/20) v) :
    (rows D F p o).fixed.fixed v = 0 := by
  rw [same_fixed]
  exact h D hv

end QG.Scalar.Integration
