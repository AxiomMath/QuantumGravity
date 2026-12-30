import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRegisteredBinding
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedUnitary

/-! The old synthesis, positive defect and two physical shifts on the
same localized table before and after registration of the operating cut. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateRegistered

open QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open QG.Canonical.MovingProduct (Cell)
open PrivateSchedule (Schedule)
open PrivateBinding (Table)
open OccupiedReserve (marked)
open OccupiedSynthesis (E)
open OccupiedSynthesis.Reserve (good good_hasSum)
open OccupiedColumn.Reserve (column occupy)
open MovingPhysicalLevels (Heads HeadVacancyOrthogonal)
open MovingVacancyGeometry (defectReference)
open OccupiedBlocks (oldProjector)

set_option maxHeartbeats 440000
set_option maxRecDepth 4000

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : Schedule (elementaryInputs c).witness radiusCalibration τ}
    (D : Table S n)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (plan : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "x₀" => QG.Scalar.Integration.finalCut F plan o
local notation "T" => table D F plan o

theorem same_occupied_attachment (a : Cell) :
    (marked (T)).attachment a = (marked D).attachment a := by
  exact congrArg (fun L => L.comp (OccupiedReserve.reindex D a).toLinearIsometry)
    (same_attachment D F plan o a)

variable (Z : ∀ a : Cell, Between completedHilbert (E c n a))
    (hZ : ∀ (j : ℕ) (v : completedHilbert.E) (s : Finset Cell),
      ∑ a ∈ s, ‖if a.dyad = j then Z a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

theorem same_good (j : ℕ) :
    good (marked (T)) Z hZ j = good (marked D) Z hZ j := by
  apply ContinuousLinearMap.ext
  intro v
  have h := good_hasSum (marked (T)) Z hZ j v
  refine (h.congr_fun ?_).unique (good_hasSum (marked D) Z hZ j v)
  intro a
  by_cases ha : a.dyad = j
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact (DFunLike.congr_fun (same_occupied_attachment D F plan o a) (Z a v)).symm
  · rw [ite_eq_right ha, ite_eq_right ha]
    rfl

private theorem defect_ext {H : Hilbert} {A B : QG.Scalar.Microscopic.DefectData H}
    (h : A.source = B.source) (hg : A.admitted = B.admitted) (hr : A.reserve = B.reserve) :
    A = B := by
  cases A
  cases B
  congr

theorem same_reserve {Q : ℕ → Op completedHilbert} (H₀ : Heads x₀ Q)
    (H₁ : Heads (elementaryInputs c).witness Q) (j : ℕ) :
    OccupiedBank.reserve (x := x₀) (Q := Q) radiusCalibration H₀ j =
    OccupiedBank.reserve (x := (elementaryInputs c).witness) (Q := Q) radiusCalibration H₁ j := by
  rfl

theorem same_column {Q : ℕ → Op completedHilbert} (H₀ : Heads x₀ Q)
    (H₁ : Heads (elementaryInputs c).witness Q) :
    column (Q := Q) (marked (T)) Z hZ H₀ = column (Q := Q) (marked D) Z hZ H₁ := by
  funext j
  refine defect_ext rfl (congrArg (fun L => L * Q j) (same_good D F plan o Z hZ j)) ?_
  exact same_reserve F plan o H₀ H₁ j

local notation "p₀" => radiusCalibration
local notation "d₀" => defectReference radiusCalibration

private theorem same_shifts {Q : ℕ → Op completedHilbert} (H₀ : Heads x₀ Q)
    (H₁ : Heads (elementaryInputs c).witness Q)
    {U V : ℕ → QG.Scalar.Microscopic.DefectData completedHilbert}
    (e : U = V)
    (hu : ∀ j, (U j).source = Q j) (hv : ∀ j, (V j).source = Q j)
    (KU : Heads x₀ (oldProjector (x := x₀) U))
    (KV : Heads (elementaryInputs c).witness (oldProjector (x := (elementaryInputs c).witness) V))
    (hU : HeadVacancyOrthogonal (x := x₀) p₀ .old d₀ (oldProjector (x := x₀) U))
    (hV : HeadVacancyOrthogonal (x := (elementaryInputs c).witness) p₀ .old d₀ (oldProjector (x := (elementaryInputs c).witness) V))
    (hQL : HeadVacancyOrthogonal (x := x₀) p₀ .late d₀ Q)
    (hQR : HeadVacancyOrthogonal (x := (elementaryInputs c).witness) p₀ .late d₀ Q) :
    (OccupiedBlocks.data (x := x₀) (Q := Q) U hu KU H₀ hU hQL).completion =
      (OccupiedBlocks.data (x := (elementaryInputs c).witness) (Q := Q) V hv KV H₁ hV hQR).completion := by
  subst V
  rfl

theorem same_occupied {Q : ℕ → Op completedHilbert} (H₀ : Heads x₀ Q)
    (H₁ : Heads (elementaryInputs c).witness Q)
    (h₀ : OccupiedActions.AnalysisCovariance (x := x₀) (n := n) Z)
    (h₁ : OccupiedActions.AnalysisCovariance (x := (elementaryInputs c).witness) (n := n) Z)
    (hQ₀ : ∀ j, Canonical.EmissionCovariance.Data (x := x₀) (Q j))
    (hQ₁ : ∀ j, Canonical.EmissionCovariance.Data (x := (elementaryInputs c).witness) (Q j))
    (hL₀ : HeadVacancyOrthogonal (x := x₀) p₀ .late d₀ Q)
    (hL₁ : HeadVacancyOrthogonal (x := (elementaryInputs c).witness) p₀ .late d₀ Q) :
    occupy (Q := Q) (marked (T)) Z hZ H₀ h₀ hQ₀ hL₀ = occupy (Q := Q) (marked D) Z hZ H₁ h₁ hQ₁ hL₁ :=
  congrArg MovingCompletion.unitary (same_shifts (Q := Q) F plan o H₀ H₁ (same_column (Q := Q) D F plan o Z hZ H₀ H₁)
    (fun _ => rfl) (fun _ => rfl)
    (OccupiedColumn.Reserve.heads (Q := Q) (marked (T)) Z hZ H₀ h₀ hQ₀)
    (OccupiedColumn.Reserve.heads (Q := Q) (marked D) Z hZ H₁ h₁ hQ₁)
    (OccupiedColumn.Reserve.oldApart (Q := Q) (marked (T)) Z hZ H₀)
    (OccupiedColumn.Reserve.oldApart (Q := Q) (marked D) Z hZ H₁) hL₀ hL₁)

end QG.Scalar.Binding.PrivateRegistered
