import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHeads
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingFactor

/-! The occupied map on the preselected moving cells. The copy
banks and their shifts do not depend on the final fit. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Canonical.MovingProduct (Cell)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedColumn.Reserve

open MovingVacancyGeometry (defectReference oldStrip lateStrip recoilRadius)
open OccupiedSynthesis (E)
open OccupiedSynthesis.Reserve (good good_hasSum good_moving good_mem_source)
open OccupiedBank (reads)
open Canonical.EmissionCovariance (Data)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
  (A : ∀ a : Cell, Between x.H (E c n a))
  (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
    ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
  {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

local notation "M₀" => D.fixed.moving
local notation "bank" => MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p)

open OccupiedBlocks (oldProjector)
open private reference from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHeads

local notation "V" => column D A hA H
local notation "P" => oldProjector (V)

variable (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
  (hQ : ∀ j, Data (x := x) (Q j))
  (hLate : MovingPhysicalLevels.HeadVacancyOrthogonal p .late (defectReference p) Q)

/-- The two whole unilateral shifts, with their physical dyadic heads. -/
def shifts : MovingPhysicalInstallation.Data p (P) Q (defectReference p) :=
  OccupiedBlocks.data (V) (fun _ => rfl) (heads D A hA H hCov hQ) H
    (oldApart D A hA H) hLate

local notation "S" => shifts D A hA H hCov hQ hLate

/-- The occupied unitary on the original field. -/
def occupy : Unitary x.H x.H := MovingCompletion.unitary (S).completion

local notation "X" => occupy D A hA H hCov hQ hLate

theorem inverse (j : ℕ) (v : x.H.E) : (X).symm (Q j v) = (V j).second v :=
  OccupiedBlocks.unitary_symm_apply (V) (fun _ => rfl) (heads D A hA H hCov hQ) H
    (oldApart D A hA H) hLate j v

theorem actions : MovingEquivariance.BlockActions (S) :=
  OccupiedBlocks.blockActions (V) (fun _ => rfl) (heads D A hA H hCov hQ) H
    (oldApart D A hA H) hLate (covariance D A hA H hCov hQ)

/-- At the level of the full occupied unitary all four actions and
the vacuum are preserved. -/
theorem equivariant : x.θ.boundary.symmetry.equivariant (X) :=
  MovingEquivariance.equivariant (S) (actions D A hA H hCov hQ hLate)

theorem low (v : x.H.E) :
    let w := x.F.number.P (Iic 2) v
    (X) w = w ∧ (X).symm w = w :=
  (S).unitary_fixes_lowNumber v

theorem fixes_fixed (hfix : ∀ j v, D.fixed.fixed (Q j v) = 0) (v : x.H.E) :
    (X) (D.fixed.fixed v) = D.fixed.fixed v ∧ (X).symm (D.fixed.fixed v) = D.fixed.fixed v := by
  have hf : (X) (D.fixed.fixed v) = D.fixed.fixed v :=
    MovingFixedSeparation.occupied_fixes_reserve D (S)
      (fun j w => (separate D A hA H j ((V j).second.adjoint w)).1) hfix v
  exact ⟨hf, (X).symm_apply_eq.mpr hf.symm⟩

theorem graph (late : MovingShiftGraph.HeadBand x (fun j v => Q j v) r) :
    GraphControl x.F.energy (X) ∧ GraphControl x.F.energy (X).symm :=
  MovingPreGraph.unitary_graph (S) (oldBand D A hA H) late

variable {f : Factors x}

/-- Install the same split, exact defect price and two shifts in the
frozen moving witness after identifying the ambient occupied map. -/
def installation (K : FixedCompression.Completion D.fixed f) (hX : (X) = f.occupied) :
    MovingInstallation.Inputs (M := FixedCompression.assignment D.fixed K)
      (Q := Q) (S).completion := by
  apply MovingFixedSeparation.installation D K (S) hX (reference p)
  intro j v
  let y := (V j).second.adjoint v
  exact ⟨good D A hA j (Q j y), OccupiedBank.reserve p H j ((V j).root y),
    good_moving D A hA j (Q j y), reads p H j _, rfl⟩

/-- The moving projection of each inverse column is the actual
dyad-local synthesis using the original preselected row isometries. -/
theorem moving_sum (j : ℕ) (v : x.H.E) :
    HasSum (fun a : Cell => if a.dyad = j then
      D.attachment a (A a (Q j v)) else 0)
      (M₀ ((X).symm (Q j v))) := by
  rw [inverse, (separate D A hA H j v).2]
  exact good_hasSum D A hA j (Q j v)

end QG.Scalar.Binding.OccupiedColumn.Reserve

namespace QG.Scalar.Binding.PhysicalBindingFactor

open QG.Witness QG.Boson OccupiedSynthesis

variable {c : Constants} {n : ℕ} {C τ : ℝ}

/-- The occupied factor on the original completed Fock carrier, before
the final and stopped registrations, for the selected clock analysis. -/
def reserveOccupied (D : OccupiedReserve (elementaryInputs c).witness radiusCalibration n C τ)
    (A : ∀ a : Cell, Between completedHilbert (E c n a))
    (hA : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op completedHilbert} (H : MovingPhysicalLevels.Heads (elementaryInputs c).witness Q)
    (hCov : OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := (elementaryInputs c).witness) (Q j))
    (hLate : MovingPhysicalLevels.HeadVacancyOrthogonal (x := (elementaryInputs c).witness) radiusCalibration .late
      (MovingVacancyGeometry.defectReference radiusCalibration) Q)
    (late : MovingShiftGraph.HeadBand (elementaryInputs c).witness (fun j v => Q j v) r) :
    FactorMap (elementaryBoundary c) where
  map := OccupiedColumn.Reserve.occupy D A hA H hCov hQ hLate
  symmetry := OccupiedColumn.Reserve.equivariant D A hA H hCov hQ hLate
  forward := (OccupiedColumn.Reserve.graph D A hA H hCov hQ hLate late).1
  backward := (OccupiedColumn.Reserve.graph D A hA H hCov hQ hLate late).2

end QG.Scalar.Binding.PhysicalBindingFactor

namespace QG.Scalar.Binding.OccupiedColumn

set_option maxRecDepth 4000
set_option maxHeartbeats 780000

open MovingVacancyGeometry (defectReference)
open OccupiedSynthesis (E)
open Canonical.EmissionCovariance (Data)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ)
    (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

variable {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)
variable (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Data (x := x) (Q j))
    (hLate : MovingPhysicalLevels.HeadVacancyOrthogonal p .late (defectReference p) Q)

local notation "V" => column D A hA H
local notation "K" => Reserve.heads (OccupiedReserve.original D) A hA H hCov hQ
local notation "E₀" => Reserve.oldApart (OccupiedReserve.original D) A hA H

def shifts : MovingPhysicalInstallation.Data p
    (OccupiedBlocks.oldProjector (V)) Q (defectReference p) :=
  OccupiedBlocks.data (V) (fun _ => rfl) K H E₀ hLate

local notation "S" => shifts D A hA H hCov hQ hLate

def occupy : Unitary x.H x.H :=
  MovingCompletion.unitary (S).completion

local notation "X" => occupy D A hA H hCov hQ hLate

theorem inverse (j : ℕ) (v : x.H.E) :
    (X).symm (Q j v) = (V j).second v :=
  OccupiedBlocks.unitary_symm_apply (V) (fun _ => rfl) K H E₀ hLate j v

theorem low (v : x.H.E) :
    let w := x.F.number.P (Iic 2) v
    (X) w = w ∧ (X).symm w = w :=
  (S).unitary_fixes_lowNumber v

theorem fixes_fixed (hfix : ∀ j v, D.fixed.fixed (Q j v) = 0) (v : x.H.E) :
    (X) (D.fixed.fixed v) = D.fixed.fixed v ∧ (X).symm (D.fixed.fixed v) = D.fixed.fixed v := by
  have hf : (X) (D.fixed.fixed v) = D.fixed.fixed v :=
    MovingFixedSeparation.occupied_fixes_fixed D (S)
      (fun j w => (Reserve.separate (OccupiedReserve.original D) A hA H j ((V j).second.adjoint w)).1) hfix v
  exact ⟨hf, (X).symm_apply_eq.mpr hf.symm⟩

theorem actions : MovingEquivariance.BlockActions (S) :=
  OccupiedBlocks.blockActions (V) (fun _ => rfl) K H E₀ hLate
    (Reserve.covariance (OccupiedReserve.original D) A hA H hCov hQ)

end QG.Scalar.Binding.OccupiedColumn

namespace QG.Scalar.Binding.PhysicalBindingFactor

open QG.Witness QG.Boson OccupiedSynthesis

variable {c : Constants} {n : ℕ} {C τ : ℝ}

def occupied (D : BindingReserveInputs.Data (elementaryInputs c).witness radiusCalibration n C τ)
    (A : ∀ a : Cell, Between completedHilbert (E c n a))
    (hA : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)
    {Q : ℕ → Op completedHilbert} (H : MovingPhysicalLevels.Heads (elementaryInputs c).witness Q)
    (hCov : OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := (elementaryInputs c).witness) (Q j))
    (hLate : MovingPhysicalLevels.HeadVacancyOrthogonal (x := (elementaryInputs c).witness)
      radiusCalibration .late (MovingVacancyGeometry.defectReference radiusCalibration) Q)
    (late : MovingShiftGraph.HeadBand (elementaryInputs c).witness (fun j v => Q j v) r) :
    FactorMap (elementaryBoundary c) where
  map := OccupiedColumn.occupy D A hA H hCov hQ hLate
  symmetry := MovingEquivariance.equivariant _
    (OccupiedColumn.actions D A hA H hCov hQ hLate)
  forward := (MovingPreGraph.unitary_graph (OccupiedColumn.shifts D A hA H hCov hQ hLate)
    (OccupiedColumn.oldBand D A hA H) late).1
  backward := (MovingPreGraph.unitary_graph (OccupiedColumn.shifts D A hA H hCov hQ hLate)
    (OccupiedColumn.oldBand D A hA H) late).2

end QG.Scalar.Binding.PhysicalBindingFactor
