import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows
import QG.Scalar.Fields.Newton.Profiles.NewtonColourRow

/-! Commutation passes from the two-sided terms to the fixed-count
Newton series and its strong energy-window limit. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private spin_commutes_shell_event from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionRows

private theorem shell_subtraction_newton_row_event
    {c : Constants} {Y : Type} [MeasurableSpace Y]
    (O : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    {N : ℕ} {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}
    {B : ℕ → Op completedHilbert} {keep : ℕ → Prop} [DecidablePred keep]
    {A : ℕ → Op completedHilbert} (hA : NewtonColourAt w U B keep A)
    (hB : ∀ i, Commute ((O.spectral completedSectors).P F) (B i))
    (hS : ∀ i, keep i → ∀ D ≥ (0 : ℝ),
      Commute ((O.spectral completedSectors).P F) (w.datedShell completedSectors (U D) i))
    (n : ℕ) :
    Commute ((O.spectral completedSectors).P F) (A n) := by
  let P := (O.spectral completedSectors).P F
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hQ : Commute P Q := spin_commutes_shell_event O hF ShellObservable.number measurableSet_Iic
  let E (D : ℝ) : Op completedHilbert := (base c).F.energy.P (Iic D)
  have hClip (D : ℝ) (hD : 0 ≤ D) : Commute P (E D * A n * E D) := by
    let row i := if keep i then B i * w.datedShell completedSectors (U D) i * B i * Q else 0
    have hRow : HasSum row (E D * A n * E D) := hA.window D hD n
    refine (hRow.mul_left P).unique ((hRow.mul_right P).congr_fun fun i => ?_)
    change P * row i = row i * P
    by_cases hi : keep i
    · simp only [row, ite_eq_left hi]
      exact ((((hB i).mul_right (hS i hi D hD)).mul_right (hB i)).mul_right hQ).eq
    · simp only [row, ite_eq_right hi, zero_mul, mul_zero]
  apply ContinuousLinearMap.ext
  intro v
  change P (A n v) = A n (P v)
  refine tendsto_nhds_unique ((P.continuous.tendsto (A n v)).comp (hA.strong n v)) ?_
  exact (hA.strong n (P v)).congr fun i => (DFunLike.congr_fun
    (hClip i (Nat.cast_nonneg i)).eq v).symm

end QG.Scalar.Dynamics.Radiation
