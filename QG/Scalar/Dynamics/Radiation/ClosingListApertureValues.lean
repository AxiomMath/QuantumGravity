import QG.Scalar.Dynamics.Radiation.LargeApertureStages
import QG.Scalar.Fields.Newton.Activation.NewtonGramDyad
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Newton.Readings.HighTrialRow

/-! The Newton scalar and signed phase row on the installed aperture stages. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel Boson Recognition Fields Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (freeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

section Dyad

variable {c : Constants} {x : Realized c} {M : UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : Stages A b ℓ C₀)

/-- The dyad coefficient with the installed polynomials and the supplied readings. -/
def dyadValue (f : Amp) (L : ℝ) (i : ℕ) (w : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    newtonGramTerm d A f L i (newtonGramSoftValue (P.words j) f L (scale i) w)
  else 0

theorem dyad_value_eq (f : Amp) (L : ℝ) {i : ℕ} (hi : m ≤ i)
    (hj : P.first ≤ d.windows.stage (scale i)) (w : ℝ → ℝ × ℝ × ℝ) :
    let j := ⟨d.windows.stage (scale i),hj⟩
    dyadValue d P f L i w =
      newtonGramTerm d A f L i (newtonGramSoftValue (P.words j) f L (scale i) w) := by
  rw [dyadValue, dite_eq_left hi]

end Dyad

section Signed

variable {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : Stages A (fun j => b j) ℓ C₀)

/-- The dyad coefficient evaluated on the two physical Wick readings. -/
def signedValue (f : Amp) (L : ℝ) (i : ℕ) : ℝ :=
  dyadValue d P f L i (newtonDyadWick d a (fun j => b j) ℓ f L i)

theorem signed_value_eq (f : Amp) (L : ℝ) {i : ℕ} (hi : m ≤ i)
    (hj : P.first ≤ d.windows.stage (scale i)) :
    let j := ⟨d.windows.stage (scale i),hj⟩
    signedValue d P f L i =
      newtonGramTerm d A f L i (newtonGramSoftValue (P.words j) f L (scale i)
        (newtonDyadWick d a (fun j => b j) ℓ f L i)) :=
  dyad_value_eq d P f L hi hj _

end Signed

private abbrev E := ↥freeSpace

variable {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : Stages A (fun j => b j) ℓ C₀)

/-- The signed phase interaction at one dyad of the installed trial. -/
def trialRow {L : ℝ} (hL : 0 < L) (i : ℕ) : E → ℝ :=
  if hi : m ≤ i then
    let j := d.windows.stage (scale i)
    let hj := (P.onset i hi).choose
    let W := P.words ⟨j,hj⟩
    highPhysicalRow d A.profiles a i hL (P.start.trans hj) (P.lower j hj)
      (P.upper j hj) (P.widths j hj) W.saturation W.slack
  else 0

theorem trial_row_eq {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i)
    (hj : P.first ≤ d.windows.stage (scale i)) :
    let j := d.windows.stage (scale i)
    let W := P.words ⟨j,hj⟩
    trialRow d P hL i = highPhysicalRow d A.profiles a i hL (P.start.trans hj)
      (P.lower j hj) (P.upper j hj) (P.widths j hj) W.saturation W.slack := by
  rw [trialRow, dite_eq_left hi]

end QG.Scalar.Dynamics.Radiation.Aperture
