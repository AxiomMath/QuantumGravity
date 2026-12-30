import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion

/-! `sp:II:dy:share`. On the second clock the colour coefficient carries the logarithmic
share. At an arbitrary prefix the leading label is a weighted amplitude. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

structure ResponseShareJet (c : Constants) (W : Windows) (δ a : ℝ) (L b : ℕ → ℝ)
    (x : ℕ → Amp) (u : Amp) (v : ℕ → Amp) : Prop where
  entry : BroadEntry c L b x
  linear : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u)
  quadratic : MiddleInput (broadShareCost W δ a L b) v
  error : BroadSmall b (fun n => x n - (b n • u + (b n)^2 • v n))

end QG.Scalar.Fields
