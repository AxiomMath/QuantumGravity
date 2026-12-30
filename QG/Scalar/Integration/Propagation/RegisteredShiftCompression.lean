import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Scattering.RadialRegistration

/-! Transfer of shell support from the two source copies to the fixed
head of the first binding chain. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Witness Boson ContinuousLinearMap
open Canonical.BindingRanges (rowSpan)
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open Scattering.RadialRegistration (base)

open private fixed_eq_complement from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedRowProjections
open private supported_add from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPair
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false

/-- Support on both source copies gives support on every placed first head,
including rows whose moving component has been removed. -/
theorem first_head_supported {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S n) (P : Unitary completedHilbert completedHilbert) (m : ℕ)
    {f : ∀ l, Shell l → Spins l → Prop}
    (h : floor n ≤ m → ∀ (copy : Bool) (u : completedHilbert.E),
      u ∈ rowSpan (base c) QG.Scalar.Binding.radiusCalibration m copy Set.univ → Supported (base c) (P u) f) :
    ∀ v, Supported (base c) (P (T.chains.first.level 0 m v)) f := by
  intro v
  rw [QG.Scalar.Binding.BindingChainAssembly.first_head T.chains]
  by_cases hm : floor n ≤ m
  · let R := QG.Scalar.Binding.RowProjections.row (base c) QG.Scalar.Binding.radiusCalibration (floor n) m
    have hcopy (copy : Bool) (u : completedHilbert.E) :
        Supported (base c) (P (R copy u)) f := by
      apply h hm copy
      rw [← QG.Scalar.Binding.RowProjections.rowRange (base c) QG.Scalar.Binding.radiusCalibration (floor n) m hm copy]
      exact ⟨u, rfl⟩
    change Supported (base c)
      (P (QG.Scalar.Binding.FixedRowProjections.fixed QG.Scalar.Binding.radiusCalibration (base c) (floor n) T.fixed.moving m v)) f
    rw [fixed_eq_complement, add_apply, mul_apply_eq_comp]
    erw [P.map_add]
    exact supported_add (base c) (hcopy false v) (hcopy true ((1 - T.fixed.moving) v))
  · erw [QG.Scalar.Binding.BindingCopySupport.fixedRow_beforeFloor T.fixed (lt_of_not_ge hm), zero_apply, P.map_zero]
    exact zero_supported f

end QG.Scalar.Integration.RegisteredShift
