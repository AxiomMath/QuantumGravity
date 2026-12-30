import QG.Canonical.InstalledSupply
import QG.Scalar.Laboratory.Controls.LabFrameOccupation

/-! A comparison read on a larger sector. Keep exactly the forty marked
legs and let the other momenta range up to the physical separation edge.
The canonical selector can then be applied at either end of a comparison. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {j : ℕ}

def SeparatedBands (x : Realized c) (j : ℕ) : Prop :=
  2 ≤ j ∧ ∀ (i : Fin 40) (p : Space3),
    |c.length * ‖p‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ) → lowEdge x ≤ c.length * ‖p‖

def lowRegion (x : Realized c) : Set Space3 := {k | c.length * ‖k‖ < lowEdge x}

def BandRead (x : Realized c) (j : ℕ) (v : x.H.E) (u : Forty → x.H.E) : Prop :=
  Integrable u ∧ MemLp u 2 volume ∧ ∀ m, ∀ᵐ p : Forty ∂volume, ∀ᵐ k : Shell m ∂volume,
    x.F.wave m (u p) k =
      if ∀ i, k i ∈ lowRegion x then splitHigh x j v p m k else 0

def bandProfile (c : Constants) (j : ℕ) (u : Forty → x.H.E) (X : Forty) : x.H.E :=
  ∫ p, positionRow c (physicalS j) p X • u p

def bandProduct (c : Constants) (j : ℕ) (h : Amp) (p : Forty) : ℂ :=
  if highSupport c j p then ∏ i, h (p i) sc else 0

def bandScalar (c : Constants) (j : ℕ) (h : Amp) (X : Forty) : ℂ :=
  ∫ p, positionRow c (physicalS j) p X * bandProduct c j h p

abbrev FrameSpace (H : Hilbert) := Lp H.E 2 (volume : Measure Forty)

end QG.Scalar.Measurements.Laboratory
