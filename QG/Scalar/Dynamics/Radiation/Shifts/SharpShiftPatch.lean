import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionActive

/-! Exterior patch events on the original waves through the physical word. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

def ShiftExterior (c : Constants) (H : ℝ) (P : SpinShellObservable Prop) : Prop :=
  colourOrthogonalSpecies P ∧
    (∀ ⦃V : Set Space3⦄, V ⊆ {k | frequency c k ≤ H} → P.ignoresActive V) ∧
    SharpConversionIgnores P c H

def ShiftPreserves (c : Constants) (H : ℝ) (V : Unitary completedHilbert completedHilbert) : Prop :=
  ∀ P : SpinShellObservable Prop, ShiftExterior c H P →
    ∀ v, Supported (base c) v (fun _ k σ => P.value k σ) →
      Supported (base c) (V v) (fun _ k σ => P.value k σ)

theorem ShiftExterior.mono {c : Constants} {H H' : ℝ} {P : SpinShellObservable Prop}
    (hP : ShiftExterior c H P) (h : H' ≤ H) : ShiftExterior c H' P := by
  refine ⟨hP.1, ?_, ?_⟩
  · intro V hV
    exact hP.2.1 (fun k hk => (hV hk).trans h)
  · intro d n p x hp
    exact hP.2.2 p x (fun i => (hp i).trans h)

theorem ShiftPreserves.threshold {c : Constants} {H H' : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (hV : ShiftPreserves c H V) (h : H ≤ H') : ShiftPreserves c H' V :=
  fun P hP v hv => hV P (ShiftExterior.mono hP h) v hv

theorem ShiftPreserves.trans {c : Constants} {H : ℝ}
    {V U : Unitary completedHilbert completedHilbert}
    (hV : ShiftPreserves c H V) (hU : ShiftPreserves c H U) :
    ShiftPreserves c H (V.trans U) :=
  fun P hP v hv => hU P hP (V v) (hV P hP v hv)

open private colour_spin_support_iff from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
open private impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin

theorem ShiftPreserves.of_commutes {c : Constants} {H : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (hV : ∀ P : SpinShellObservable Prop, ShiftExterior c H P →
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) V) :
    ShiftPreserves c H V := by
  intro P hP v hv
  have hSupport (z : completedHilbert.E) :
      Supported (base c) z (fun _ k σ => P.value k σ) ↔
        (P.spectral completedSectors).P ({True} : Set Prop)ᶜ z = 0 := by
    rw [← impulse_housing_eq (base c) completedSectors rfl]
    exact colour_spin_support_iff (x := base c) P z
  apply (hSupport _).mpr
  rw [hV P hP v, (hSupport _).mp hv, map_zero]

theorem ShiftPreserves.symm_of_commutes {c : Constants} {H : ℝ}
    {V : Unitary completedHilbert completedHilbert}
    (hV : ∀ P : SpinShellObservable Prop, ShiftExterior c H P →
      Function.Commute ((P.spectral completedSectors).P ({True} : Set Prop)ᶜ) V) :
    ShiftPreserves c H V.symm := by
  apply ShiftPreserves.of_commutes
  intro P hP v
  apply V.injective
  rw [V.apply_symm_apply]
  simpa only [V.apply_symm_apply] using (hV P hP (V.symm v)).symm

end QG.Scalar.Dynamics.Radiation
