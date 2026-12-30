import QG.Canonical.BlackHoles.MassClock
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum
import QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation

/-! The measured prompt fraction on the common dyadic partition. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH
open QG.Scalar.Binding.BoundedBlockSpectrum
open private active_finite from QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

namespace RegisteredClockBlocks

variable {s : Schedule} (d : Canonical.BH.Compression x J s)

/-- The installed count-guarded operators enter with the original
squared partition weights, including the low-frequency transition. -/
def lineFractionOperator (b : ℝ) : Op x.H :=
  ∑ j ∈ (active_finite b).toFinset, s.χ j b ^ 2 • d.Z j

theorem lineFractionOperator_selfAdjoint (b : ℝ) :
    IsSelfAdjoint (lineFractionOperator d b) := by
  rw [IsSelfAdjoint, lineFractionOperator, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (show IsSelfAdjoint (s.χ j b ^ 2) from star_trivial _).smul
    (d.windows.fraction j).1

/-- The fraction resolution is fixed before placement by the same
compression that supplies the original band. -/
def lineFractionSpectrum (b : ℝ) : Spectrum x.H :=
  boundedSpectrum _ (lineFractionOperator_selfAdjoint d b)

end RegisteredClockBlocks

variable (d : Canonical.BH.HighClock x f J)

def registeredClockOperator (b : ℝ) : Op x.H :=
  RegisteredClockBlocks.lineFractionOperator d.data b

theorem registeredClockOperator_selfAdjoint (b : ℝ) :
    IsSelfAdjoint (registeredClockOperator d b) :=
  RegisteredClockBlocks.lineFractionOperator_selfAdjoint d.data b

/-- Use the actual bounded self-adjoint operator on the whole Hilbert space. -/
def registeredClockSpectrum (b : ℝ) : Spectrum x.H :=
  RegisteredClockBlocks.lineFractionSpectrum d.data b

theorem registeredClockPartition (b : ℝ) :
    Canonical.BH.partition d b (registeredClockSpectrum d b) := by
  refine ⟨_, boundedSpectrum_operator _ (registeredClockOperator_selfAdjoint d b), fun v => ?_⟩
  simp only [registeredClockOperator, RegisteredClockBlocks.lineFractionOperator, sum_apply, smul_apply]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have hz : d.s.χ j b = 0 := by
    by_contra hn
    have h := (d.s.support j).2.1 (subset_tsupport _ hn)
    have hp : 0 < r j := by unfold r; positivity
    exact hj ((active_finite b).mem_toFinset.mpr (show active b j from
      ⟨by linarith only [hp, h.2], by linarith only [hp, h.1]⟩))
  simp [hz]

end QG.Scalar.Integration
