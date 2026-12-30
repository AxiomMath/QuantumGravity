import QG.Canonical.BlackHoles.ClockFit
import QG.Canonical.BlackHoles.LinearTrapping

/-! Volume IV · Regular comparison. A single dyadic Hamiltonian and a single solution
operator in elapsed time are fixed before the marks. The coherent comparison tests
transverse derivatives at each used centre, including all mixed derivatives of a fixed
finite test list. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace QG.Canonical.BH
open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

structure FitModel (x : Realized c) (J : ℝ) where
  factors : Factors x
  clock : HighClock x factors J
  symbols : Fits
  path : ℝ → Amp → ℝ → Amp

def nativeRead (d : HighClock x f J) (j : ℕ) (fraction : Bool) (z : Amp) :=
  let u := x.F.D (r j • dilate (length c (r j)) z) x.F.o
  if fraction then (ev u (d.data.windows.Z j)).re
  else rawMean (d.data.windows.fit j) u

/-- The scale and list are fixed before the finite-dimensional derivative
is taken. Order zero tests the value, order one the vector field, order
two the transverse linearization. -/
def symbolJet (d : HighClock x f J) (b : Fits) (R : ℝ) (j : ℕ) (y : Amp)
    {n : ℕ} (v : Fin n → Amp) (k : ℕ) (fraction : Bool) (ε : ℝ) :=
  let z := fun p : Fin n → ℝ => native R j (y + ∑ i, p i • toEnergy units (v i))
  let read := fun p => nativeRead d j fraction (z p)
  let symbol := fun p => (if fraction then b.fraction else b.energy) j (z p)
  ContDiffAt ℝ k symbol 0 ∧ ContDiffAt ℝ k read 0 ∧
    ‖iteratedFDeriv ℝ k (read - symbol) 0‖ ≤ ε

def calibratedJets (d : HighClock x f J) (b : Fits) (centres : ℝ → Set Amp) :=
  ∀ n (v : Fin n → Amp), (∀ i, Annular (v i)) → ∀ k : ℕ, ∀ ε > (0:ℝ),
    ∀ᶠ R in atTop, ∀ y ∈ centres R, ∀ j ≥ d.s.floor,
      (R*e₀ y ∈ tsupport (d.s.χ j) → symbolJet d b R j y v k false (R^(-2+ε))) ∧
      (active R j → symbolJet d b R j y v k true (R^(-2+ε)))

namespace FitModel
open LinearTrapping
variable {ι : Type*} (M : FitModel x J) (y : ι → ℝ → Amp) (start : ι → ℝ → ℝ)

def orbit : LinearTrapping.Orbit ι := fun R p A t =>
  M.path R (y p (start p A)) (t - start p A)

def travels (marks : Marks ι) :=
  fun p A t => ∃ u, marks p A u ∧ t ∈ Set.uIcc (start p A) u

def centres (marks : Marks ι) (R : ℝ) :=
  {z | ∃ p A t, travels start marks p A t ∧ (z = y p t ∨ z = M.orbit y start R p A t)}

def solves (marks : Marks ι) :=
  (∀ᶠ R in atTop, ∀ p A t, travels start marks p A t →
    M.orbit y start R p A (start p A) = y p (start p A) ∧
    motion M.clock.s M.symbols R (M.orbit y start R p A) t) ∧
  calibratedJets M.clock M.symbols (M.centres y start marks)

def errors (marks : Marks ι) (R : ℝ) : Set ℝ :=
  insert 0 {e | ∃ p A t, marks p A t ∧
    e = normAmp (toAmp units (M.orbit y start R p A t) - toAmp units (y p t))}

def uniformError (marks : Marks ι) (ecl : ℝ → ℝ) :=
  ∀ᶠ R in atTop, BddAbove (M.errors y start marks R) ∧
    ecl R = sSup (M.errors y start marks R)

end FitModel
end QG.Canonical.BH
