import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationWindowBounds
import QG.Scalar.Scattering.UpperClock.Operators.UpperWindowBorel

/-! The calibration switches of `sp:I:qu:cal-weights` and `sp:I:qu:cal-unitary`. The band
and the two normalizers are written on the original free momenta. In Q₀ and Q∞ we use |p|
T∞(p)^2 = min |p| 1. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.RadialDelay Canonical.CellRegion

/-- The smallest dyadic power above j^128. -/
def width (j : ℕ) : ℝ := 2 ^ Nat.clog 2 (j^128)

def unitBand (j : ℕ) : Set Space3 := {p | ‖p‖ ∈ Ico (width j)⁻¹ (width j)}

def band (d j : ℕ) : Set Space3 := (fun k => (2:ℝ)^d • k) ⁻¹' unitBand j

def qBand (c : Constants) (d j : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  (∑ i, if k i ∈ band d j then c.hbar * min ‖k i‖ ((2:ℝ)^d)⁻¹ else 0) / (2:ℝ)^d

def qGlobal (c : Constants) (d : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  load c d k / (2:ℝ)^d

def sigma (c : Constants) (d j : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i, if k i ∈ band d j then (c.hbar * ‖k i‖)^2 else 0

def beta (j a : ℕ) (s : ℝ) : ℝ := step ((j:ℝ)^a * s) * step ((j:ℝ)^a / s)

def normalizer (j : ℕ) (s t : ℝ) : ℝ := s⁻¹ * beta j 128 s * beta j 32 t

def gateValue (c : Constants) (W : Windows) (start D : ℝ) (d : ℕ)
    {n : ℕ} (k : Shell n) : ℝ :=
  let j := W.stage (2^d)
  if k ∉ windowSet c W n ∧ ¬carrier c W start k ∧ sigma c d j k ≤ D^2 then
    normalizer j (qBand c d j k) (qGlobal c d k)
  else 0

def allowance (c : Constants) (j : ℕ) : ℝ := (j:ℝ)^32 * width j / c.hbar

/-- All these inequalities hold on a common tail of any slow schedule. -/
structure Late (c : Constants) (W : Windows) (d : ℕ) : Prop where
  stage : 3 ≤ W.stage (2^d)
  small : 2 * (W.stage (2^d) : ℝ)^128 ≤ (2:ℝ)^Nat.sqrt d
  far : 4 ≤ d
  large : 4 * c.hbar < (2:ℝ)^d

end QG.Scalar.Scattering.ParticleCalibration
