import QG.Scalar.Integration.Shapes.RegisteredShapeSourceOld
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningColumn
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedEnlargement

/-! Untruncated old recoil coefficients before registration. They use the
same physical split and regrouping as the stopped optical line. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open Canonical.BH.IdleLaw (Live Table RecoilSpace)
open Canonical.BH.OldSource (Points measure)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryLink (FeedInputs source)
open QG.Scalar.Microscopic.PhysicalRecoilEventCovariance (completedFrozenInput frozenNativeColumn)
open Barriers.ApertureCoherentLift (system_frozenOptical)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open RegisteredEmission.ShapeGrid (sectionOld sectionOld_budget sectionOld_source)
open private opticalColumn_memLp inputCoefficients_on_key from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

section Original

variable {s : Schedule} (P : LineFlights x s) (t : IdleLaw.Setting)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : P.openingMeasurable t μ)
    {n : ℕ} (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)

/-- The guarded right action, full regrouping, then the ordered label adjoint. -/
def openingOld (j : Fin n) : Lp x.H.E 2 release →L[ℂ] RecoilSpace x.H :=
  (sectionOld (residual x) rows j).comp
    (P.openingColumn t μ (residual x) (QG.Scalar.Binding.OccupiedEnlargement.travel x t.1).regroup h)

/-- One squared norm pays for all old components at once. -/
theorem openingOld_budget (u : Lp x.H.E 2 release) :
    (∑ j, ‖P.openingOld t h rows j u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
  (sectionOld_budget (residual x) rows _).trans
    (pow_le_pow_left₀ (norm_nonneg _)
      (P.openingColumn_contract t μ (residual x) (QG.Scalar.Binding.OccupiedEnlargement.travel x t.1).regroup h u) 2)

end Original

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F} (a : Canonical.BH.Inputs sys)
    (flight : StoppedRows a) (s : Live sys)
    (reads : ∀ j (hj : sys.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "K" => a.released.placement (r s.val.1)
local notation "P" => installed a flight

/-- Evaluation on the original label agrees with the native frozen
column. The key guard is invisible on the completed input projection. -/
theorem openingColumn_native (T : Table sys) (h : (P).openingMeasurable s.val (K).labelMeasure)
    (v : x.H.E) :
    (P).openingColumn s.val (K).labelMeasure (K).residual ((K).travel s.val.1).regroup h
      (completedFrozenInput s reads v) = frozenNativeColumn reads s T v := by
  let u := completedFrozenInput s reads v
  apply Lp.ext
  refine ((P).openingColumn_ae s.val _ _ _ h u).trans ?_
  refine EventuallyEq.trans ?_ (opticalColumn_memLp reads s T v).coeFn_toLp.symm
  filter_upwards [inputCoefficients_on_key reads s T v] with q hq
  change lineFibre x _ _ ((P).openingGuard s.val) q (u q) =
    system_frozenOptical a s.val.1 q.1 (u q)
  by_cases hk : IdleLaw.key q.1.1 = s.val
  · let V := (a.released.frozen (Canonical.SpatialInput.oldLabel q.1)).comp
      a.released.incident.field.symm.toLinearIsometry
    have he : (P).openingGuard s.val q = V.toContinuousLinearMap := by
      rw [openingGuard, ite_eq_left hk]
      exact ContinuousLinearMap.ext (openingRight_installed a flight _ s q.1 hk)
    unfold lineFibre
    rw [he]
    rfl
  · rw [show u q = 0 from hq hk, map_zero, map_zero]

variable {b : Radius} {p : Body.Calibration b} {A : Family sys}
    {cal : Canonical.IncidentCalibration.OnInputs a}
    [∀ t : Live sys, IsSeparable (a.released.placement (r t.val.1)).labelMeasure]
    [∀ t : Live sys, SFinite (a.released.placement (r t.val.1)).labelMeasure]
    (inputs : ∀ t : Live sys, FeedInputs (p := p) cal A t)

local notation "rows" => (inputs s).original.labels.comp (inputs s).sections.pre

/-- On the marked split this is exactly the old coefficient of the
stationary source, for the original sections before onto completion. -/
theorem openingOld_source (h : (P).openingMeasurable s.val (K).labelMeasure)
    (labels : (inputs s).original.split = (K).residual)
    (split : (K).residual = residual x)
    (regroup : ((K).travel s.val.1).regroup = (QG.Scalar.Binding.OccupiedEnlargement.travel x s.val.1).regroup)
    (v : x.H.E) (j : Fin (A.table.atKey s).orient) :
    (P).openingOld s.val h rows j (completedFrozenInput s reads v) =
      (source reads inputs s).old j v := by
  rw [openingOld, ContinuousLinearMap.comp_apply, ← regroup, ← split,
    openingColumn_native a flight s reads A.table, ← labels]
  exact sectionOld_source s reads inputs v j

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
