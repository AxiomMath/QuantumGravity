import QG.Scalar.Fields.Transfers.MovingWickCovariance
import QG.Scalar.Fields.Operators.Extension

/-! A linear generator or its quadratic Wick correction has a
vacuum column, a one-particle direction and a scalar part after
translation by a coherent state. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields QG.Spectral
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

inductive ProbeTerm where
  | ordinary (d : Amp) (hd : Amplitude d)
  | wick (P : WickForm)

namespace ProbeTerm

variable {c : Constants}

def spectrum (X : ProbeTerm) (a : Shear c) (S : Sectors H) (b : WhiteBasis) : Spectrum H :=
  match X with
  | .ordinary d _ => (generators a S b d).2
  | .wick P => P.quadraticPart.stoneSpectrum S b

def direction (X : ProbeTerm) (k : Amp) : Amp :=
  match X with
  | .ordinary d _ => d
  | .wick P => P.quadraticVelocity k

def amount (X : ProbeTerm) (k : Amp) : ℝ :=
  match X with
  | .ordinary d _ => 2 * (pairAmp k d).im
  | .wick P => (P.quadraticPart.translated (shift k)).r

theorem valid (X : ProbeTerm) (k : Amp) : Amplitude (X.direction k) := by
  cases X with
  | ordinary _ h => exact h
  | wick P => exact P.quadraticVelocity_valid k

theorem amount_zero (X : ProbeTerm) : X.amount 0 = 0 := by
  cases X <;> simp [amount, pairAmp, WickForm.translated, WickForm.quadraticPart]

theorem wick_zero (P : WickForm) : (wick P).direction 0 =ᵐ[volume] 0 := by
  have h : riesz (0 : WhiteLinear) = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left]
    exact riesz_apply (0 : WhiteLinear) v
  simpa only [direction, WickForm.quadraticVelocity, shift_zero, WickForm.translated,
    WickForm.quadraticPart, map_zero, smul_zero, zero_add, WickForm.drift, h] using config_zero

end ProbeTerm

end QG.Scalar.Measurements.Laboratory
