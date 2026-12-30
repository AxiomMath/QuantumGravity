import QG.Scalar.Scattering.Shifts.FieldShiftAction
import QG.Scalar.Scattering.Shifts.HardShiftGatedAdjoint

/-! The active two-leg polarization is selected at each spectator spin
before performing the symmetric Wick lift. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c} {B : ℝ}

def pairShiftBlock (hB : 0 < B) (hb : B ≤ c.mass/2)
    (Q : ∀ n, Spins n → Op x.H) (n : ℕ) (u v : x.H.E) : ℂ :=
  let P := cut x B (n+3)
  (RadialForms.coefficient 2 3 n : ℂ) * ∑ b : Spins n,
    ∫ k : Shell n, LowerClock.shiftPair (hardShiftData c hB hb)
      (spectator x (Q n b (P u)) k b) (spectator x (P v) k b)

end QG.Scalar.Scattering
