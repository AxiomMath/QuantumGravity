import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationExteriorDilation
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRows
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRowSymmetry
import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFockDilation

/-! One signed term in the two-pair calibration, with the upper bound
on the band count used to realize it as a bounded operator. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition Canonical RadialDelay FittedCartesianSymmetry
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

structure BandKernel (c : Constants) (j : ℕ) where
  o : ℕ
  i : ℕ
  degree : o + i = 3
  K : Spins (o+2) → Spins (i+2) → Shell (o+2) × Shell (i+2) → ℂ
  measurable : ∀ a b, Measurable (K a b)
  C : ℝ
  bound : ∀ a b z, ‖K a b z‖ ≤ C
  support : ∀ a b {z}, K a b z ≠ 0 →
    (∀ t, z.1 t ∈ unitBand j) ∧ ∀ t, z.2 t ∈ unitBand j
  rotation : RotationLaw c K
  sign : ScalarSignLaw c K
  mate : OddMateLaw c K

theorem allowance_nonneg (c : Constants) (j : ℕ) : 0 ≤ allowance c j :=
  div_nonneg (mul_nonneg (by positivity) (width_pos j).le) c.quantum.le

def countSwitch (c : Constants) (j : ℕ) (y : ℝ) : ℝ :=
  if y ≤ allowance c j then 1 else 0

theorem countSwitch_le (c : Constants) (j : ℕ) (y : ℝ) : |countSwitch c j y| ≤ 1 := by
  unfold countSwitch
  split <;> simp

theorem countSwitch_zero (c : Constants) (j : ℕ) (y : ℝ) (hy : allowance c j < y) :
    countSwitch c j y = 0 := ite_eq_right (not_le.mpr hy)

variable {c : Constants} {j : ℕ}

theorem BandKernel.radius (P : BandKernel c j) (a b) {z} (hz : P.K a b z ≠ 0) :
    (∀ t, ‖z.1 t‖ ≤ width j) ∧ ∀ t, ‖z.2 t‖ ≤ width j :=
  ⟨fun t => ((P.support a b hz).1 t).2.le, fun t => ((P.support a b hz).2 t).2.le⟩

theorem scale_ge_one (d : ℕ) : 1 ≤ (2 : ℝ)^d := one_le_pow₀ (by norm_num)

variable (x : Realized c)

def BandKernel.paired (P : BandKernel c j) (d : ℕ) : Op x.H :=
  trialPairedWindowedFockRow x (unitBand_measurable j) (width_pos j).le
    P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j) (countSwitch c j)

def BandKernel.lab (P : BandKernel c j) (d : ℕ) : Op x.H :=
  carry (x.F.scaling (2^d)) (P.paired x d)

def BandKernel.entry (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) : Op x.H :=
  ((2 : ℝ)^d)^2 • (gate x W start D d * P.lab x d * gate x W start D d)

end QG.Scalar.Scattering.ParticleCalibration
