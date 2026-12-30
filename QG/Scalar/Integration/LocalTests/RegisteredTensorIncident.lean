import QG.Scalar.Integration.LocalTests.RegisteredTensorProfile
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
import QG.Boson.Removal.Modes

/-! Read the low TT part of an arbitrary labelled incident mode
before applying the normalized relative profile. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal
open Fields.ScalarConversion (lowBand)
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

def incident (a : ℝ) (j : ℕ) (p : Space3) (v : Fibre) : Fibre :=
  if p ∈ lowBand a j then fun d => if d = sc then 0 else trialScreenProject p v d else 0

def readOne (u : Lp ℂ 2 (dm 1)) (p : Space3) : Fibre :=
  fun d => u ((fun _ => p), fun _ => d)

def outgoing (a : ℝ) (j : ℕ) (u : Lp ℂ 2 (dm 1)) (p k : Space3) (s : Spins 2) : ℂ :=
  profile a j p k (incident a j p (readOne u p)) s

def readTwo (a : ℝ) (j : ℕ) (u : Lp ℂ 2 (dm 1)) (z : Modes 2) : ℂ :=
  outgoing a j u (z.1 0 + z.1 1) (z.1 0) z.2

end QG.Scalar.Integration.RegisteredTensor
