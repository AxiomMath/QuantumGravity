import QG.Scalar.Integration.Charts.RegisteredMarkedRestriction

/-! The same marked column and occupied unitary on a smaller chart,
using the given analysis and late head on both carriers. -/

noncomputable section

namespace QG.Scalar.Integration.ChartRestriction

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open Canonical.MovingProduct (Cell)
open OccupiedSynthesis (E)
open OccupiedSynthesis.Reserve (good good_hasSum)
open OccupiedReserve (marked)
open OccupiedColumn.Reserve (column occupy)
open OccupiedBlocks (oldProjector)
open MovingPhysicalLevels (Heads HeadVacancyOrthogonal)
open MovingVacancyGeometry (defectReference)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : ℝ}
variable (x : Realized c) (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)

local notation "x'" => cut x hs hr
local notation "p₀" => radiusCalibration
local notation "d₀" => defectReference radiusCalibration

variable {n : ℕ} {Q : ℕ → Op x.H}

theorem restrictedHeads (H : Heads x Q) : Heads x' Q :=
  ⟨H.project, H.apart, H.positiveNumber, H.recoil, H.momentum, H.sign, H.mate, H.rotation⟩

theorem restrictedAnalysisCovariance {A : ∀ a : Cell, Between x.H (E c n a)}
    (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A) :
    OccupiedActions.AnalysisCovariance (x := x') (n := n) A :=
  ⟨hCov.momentum, hCov.scalar, hCov.mate, hCov.rotation⟩

theorem restrictedEmissionCovariance {P : Op x.H}
    (hQ : Canonical.EmissionCovariance.Data (x := x) P) :
    Canonical.EmissionCovariance.Data (x := x') P :=
  ⟨hQ.momentum, hQ.scalar, hQ.mate, hQ.rotation⟩

theorem restrictedLateExclusion (hLate : HeadVacancyOrthogonal (x := x) p₀ .late d₀ Q) :
    HeadVacancyOrthogonal (x := x') p₀ .late d₀ Q := hLate

variable {τ : ℝ} (S : PrivateSchedule.Schedule x p₀ τ) (T : PrivateBinding.Table S n)

local notation "D" => marked T
local notation "D'" => marked (markedTable x hs hr S T)

theorem markedOccupiedAttachment (a : Cell) : (D').attachment a = (D).attachment a :=
  congrArg (fun L => L.comp (OccupiedReserve.reindex T a).toLinearIsometry)
    (markedRows x hs hr S T a)

variable (A : ∀ a : Cell, Between x.H (E c n a))
    (hA : ∀ (j : ℕ) (v : x.H.E) (cells : Finset Cell),
      ∑ a ∈ cells, ‖if a.dyad = j then A a v else 0‖ ^ 2 ≤ ‖v‖ ^ 2)

private theorem markedGood (j : ℕ) : good (D') A hA j = good (D) A hA j := by
  apply ContinuousLinearMap.ext
  intro v
  have h := good_hasSum (D') A hA j v
  refine (h.congr_fun ?_).unique (good_hasSum (D) A hA j v)
  intro a
  by_cases ha : a.dyad = j
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact (DFunLike.congr_fun (markedOccupiedAttachment x hs hr S T a) (A a v)).symm
  · rw [ite_eq_right ha, ite_eq_right ha]
    rfl

private theorem defect_ext {K : Hilbert} {U V : QG.Scalar.Microscopic.DefectData K}
    (hSource : U.source = V.source) (hGood : U.admitted = V.admitted)
    (hReserve : U.reserve = V.reserve) : U = V := by
  cases U
  cases V
  congr

variable (H : Heads x Q)

/-- The old column retains the full source projection, synthesis and physical defect. -/
theorem markedOccupiedColumn :
    column (Q := Q) (D') A hA (restrictedHeads x hs hr H) = column (Q := Q) (D) A hA H := by
  funext j
  exact defect_ext rfl (congrArg (fun L => L * Q j) (markedGood x hs hr S T A hA j)) rfl

private theorem completion_eq {U V : ℕ → QG.Scalar.Microscopic.DefectData x.H} (e : U = V)
    (hU : ∀ j, (U j).source = Q j) (hV : ∀ j, (V j).source = Q j)
    (oldU : Heads x' (oldProjector (x := x') U)) (oldV : Heads x (oldProjector (x := x) V))
    (hOldU : HeadVacancyOrthogonal (x := x') p₀ .old d₀ (oldProjector (x := x') U))
    (hOldV : HeadVacancyOrthogonal (x := x) p₀ .old d₀ (oldProjector (x := x) V))
    (hLate : HeadVacancyOrthogonal (x := x) p₀ .late d₀ Q) :
    (OccupiedBlocks.data (x := x') (Q := Q) U hU oldU (restrictedHeads x hs hr H)
      hOldU (restrictedLateExclusion x hs hr hLate)).completion =
    (OccupiedBlocks.data (x := x) (Q := Q) V hV oldV H hOldV hLate).completion := by
  subst V
  rfl

/-- Restrict the occupied installation while retaining the very same coefficient
analysis, source projections, defect column and both unilateral shifts. -/
theorem markedOccupied
    (hCov : OccupiedActions.AnalysisCovariance (x := x) (n := n) A)
    (hQ : ∀ j, Canonical.EmissionCovariance.Data (x := x) (Q j))
    (hLate : HeadVacancyOrthogonal (x := x) p₀ .late d₀ Q) :
    occupy (Q := Q) (D') A hA (restrictedHeads x hs hr H)
      (restrictedAnalysisCovariance x hs hr hCov) (fun j => restrictedEmissionCovariance x hs hr (hQ j))
      (restrictedLateExclusion x hs hr hLate) =
    occupy (Q := Q) (D) A hA H hCov hQ hLate := by
  exact congrArg MovingCompletion.unitary (completion_eq x hs hr H
    (markedOccupiedColumn x hs hr S T A hA H) (fun _ => rfl) (fun _ => rfl)
    (OccupiedColumn.Reserve.heads (Q := Q) (D') A hA (restrictedHeads x hs hr H)
      (restrictedAnalysisCovariance x hs hr hCov) (fun j => restrictedEmissionCovariance x hs hr (hQ j)))
    (OccupiedColumn.Reserve.heads (Q := Q) (D) A hA H hCov hQ)
    (OccupiedColumn.Reserve.oldApart (Q := Q) (D') A hA (restrictedHeads x hs hr H))
    (OccupiedColumn.Reserve.oldApart (Q := Q) (D) A hA H) hLate)

end QG.Scalar.Integration.ChartRestriction
