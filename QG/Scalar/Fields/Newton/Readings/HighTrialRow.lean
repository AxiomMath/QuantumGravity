import QG.Scalar.Fields.Newton.Readings.HighPhaseRow
import QG.Scalar.Fields.Newton.Angular.HighAngularPrice

/-! Installed finite rows, independent of the order of the energy
estimate and the chosen representatives of the physical amplitudes. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The uniform angular price is tested on the installed polynomials
and the installed width, with the same profile in every occurrence. -/
def HighTrialAngular : Prop :=
  ∀ j : {j : ℕ // P.first ≤ j},
    HighAngularPrice c a (P.start.trans j.property) (P.lower j j.property)
      (P.upper j j.property) (P.widths j j.property) (P.words j).saturation (A.profiles.epsilon j)

/-- The signed phase interaction at one dyad of the chosen trial. -/
def highTrialRow {L : ℝ} (hL : 0 < L) (i : ℕ) : E → ℝ :=
  if hi : m ≤ i then
    let j := d.windows.stage (scale i)
    let hj := (P.onset i hi).choose
    let W := P.words ⟨j,hj⟩
    highPhysicalRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
      (P.upper j hj) (P.widths j hj) W.saturation W.slack
  else 0

theorem high_trial_row_eq {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i)
    (hj : P.first ≤ d.windows.stage (scale i)) :
    let j := d.windows.stage (scale i)
    let W := P.words ⟨j,hj⟩
    highTrialRow d P hL i = highPhysicalRow d A.profiles a i hL (P.start.trans hj)
      (P.lower j hj) (P.upper j hj) (P.widths j hj) W.saturation W.slack := by
  rw [highTrialRow,dite_eq_left hi]

end QG.Scalar.Fields
