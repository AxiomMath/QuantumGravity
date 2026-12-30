import QG.Scalar.Integration.ClockLines.RegisteredLineBandKernel
import QG.Scalar.Integration.ClockLines.RegisteredLineBandSymmetry
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineMateSplit
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineNativeGram
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialEquiv

/-! Split the two added summands before choosing any clock puts. The
positive summand fills the unused part of the dyadic spatial subspace.
The reversed one is the store on the positive side. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.BH (bandProject)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

local notation "M" => fun (c : Constants) => (elementaryInputs c).witness.θ.boundary.symmetry.mate

/-- Orthogonal multiplicities of a single clock band on the elementary carrier. -/
structure LineSplit (c : Constants) (P : Op completedHilbert) where
  positive : Op completedHilbert
  negative : Op completedHilbert
  originalMate : Function.Commute P (M c)
  positiveProjection : IsStarProjection positive
  negativeProjection : IsStarProjection negative
  positiveOriginal : P * positive = 0
  negativeOriginal : P * negative = 0
  apart : positive * negative = 0
  complete : P + positive + negative = 1
  exchange : ∀ u, M c (positive u) = negative (M c u)
  positiveInfinite : ¬ FiniteDimensional ℂ positive.range
  negativeInfinite : ¬ FiniteDimensional ℂ negative.range

variable {c : Constants} {J : ℝ} {s : Schedule}

local notation "X" => (elementaryInputs c).witness

/-- Commutation with just the band event suffices. The compression
itself is redundant on that event. -/
def lineBandSplit (d : Canonical.BH.Compression X J s) (j : ℕ)
    (h : Function.Commute (d.C.P (Set.Icc (r j / 2) (2 * r j))) (M c)) :
    LineSplit c (bandProject d j) := by
  have hp : Function.Commute (bandProject d j) (M c) := by rw [lineBand_event]; exact h
  refine Classical.choice ?_
  obtain ⟨A, N, hA, hN, hPA, hPN, hAN, sum, mate, infA, infN⟩ :=
    RegisteredLineMateSplit.exists_mateSplit _ (lineBand_project d j)
      (RegisteredLineBandKernel.bandProject_kernel_infinite d j) (X).θ.boundary.symmetry hp
  exact ⟨⟨A, N, hp, hA, hN, hPA, hPN, hAN, sum, mate, infA, infN⟩⟩

theorem LineSplit.nontrivial {P : Op completedHilbert} (K : LineSplit c P) :
    K.positive ≠ 0 ∧ K.negative ≠ 0 := by
  have ne (A : Op completedHilbert) (h : ¬ FiniteDimensional ℂ A.range) : A ≠ 0 := by
    rintro rfl
    apply h
    rw [show (0 : Op completedHilbert).range = ⊥ from LinearMap.range_eq_bot.mpr rfl]
    infer_instance
  exact ⟨ne _ K.positiveInfinite, ne _ K.negativeInfinite⟩

variable (Z : RegisteredClockBlocks) (j : ℕ)
    (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)

/-- Use the same mate split in the read and the unused norm. No
separate identification or added dimension needs to be supplied. -/
theorem LineSplit.nativeGram (K : LineSplit c (bandProject d j))
    {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν}
    (norm : ∀ v, ‖R v‖ = ‖bandProject d j v‖) (support : R.range ≤ spatialSpace μ j)
    (spare : ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ)) :
    let e := lineSpatialEquiv K.positiveProjection K.positiveInfinite spare
    let y := lineUnwind Z.s j d.C R (lineAdditional e)
    (∀ t, Set.range (fun u => y u t) = (spatialSpace μ j : Set (Lp completedHilbert.E 2 ν))) ∧
    ∃ f : completedHilbert.E → ReleaseIndex → completedHilbert.E,
      Z.LineGram j μ K.negative f ∧ (∀ u, StronglyMeasurable (f u)) ∧
      ∀ u, ∀ᵐ t : ℝ ∂volume, (fun p : Front.Fine × Space3 => f u (p.1,t,p.2)) =ᵐ[ν] ⇑(y u t) := by
  exact exists_nativeGram Z j d μ norm support K.positiveProjection K.negativeProjection
    K.positiveOriginal K.complete (lineSpatialEquiv K.positiveProjection K.positiveInfinite spare)

end QG.Scalar.Integration.RegisteredClockBlocks
