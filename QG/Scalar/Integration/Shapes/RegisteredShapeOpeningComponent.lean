import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningOld
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningCut
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningMeasurable

/-! All finite complementary components through the original ageing,
Fourier, number, angular and energy cuts. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open Canonical.BH.IdleLaw (RecoilSpace)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryLink (FeedInputs source)
open QG.Scalar.Microscopic.PhysicalRecoilEventCovariance (completedFrozenInput)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 580000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

section Original

variable {s : Schedule} (P : LineFlights x s) (t : IdleLaw.Setting)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : P.openingMeasurable t μ)
    {n : ℕ} (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)

/-- The original old leg immediately before free flight. -/
def openingComponent (j : Fin n) : Lp x.H.E 2 release →L[ℂ] RecoilSpace x.H :=
  (P.openingCut t).comp (P.openingOld t h rows j)

theorem openingComponent_budget (u : Lp x.H.E 2 release) :
    (∑ j, ‖P.openingComponent t h rows j u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
  (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (P.openingCut_contract t (P.openingOld t h rows j u)) 2)).trans (P.openingOld_budget t h rows u)

end Original

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {sys : Canonical.BH.System w f J F} (a : Canonical.BH.Inputs sys)
    (flight : StoppedRows a) (s : Canonical.BH.IdleLaw.Live sys)
    (reads : ∀ j (hj : sys.clock.s.floor ≤ j), ReleasedRead a hj)
    {b : Radius} {p : Body.Calibration b} {A : Family sys}
    {cal : Canonical.IncidentCalibration.OnInputs a}
    [∀ t : Canonical.BH.IdleLaw.Live sys, IsSeparable (a.released.placement (r t.val.1)).labelMeasure]
    [∀ t : Canonical.BH.IdleLaw.Live sys, SFinite (a.released.placement (r t.val.1)).labelMeasure]
    (inputs : ∀ t : Canonical.BH.IdleLaw.Live sys, FeedInputs (p := p) cal A t)

local notation "K" => a.released.placement (r s.val.1)
local notation "G" => source reads inputs s
local notation "rows" => (inputs s).original.labels.comp (inputs s).sections.pre

theorem openingComponent_source
    (labels : (inputs s).original.split = (K).residual)
    (split : (K).residual = residual x)
    (regroup : ((K).travel s.val.1).regroup = (QG.Scalar.Binding.OccupiedEnlargement.travel x s.val.1).regroup)
    (v : x.H.E) (j : Fin (A.table.atKey s).orient) :
    (installed a flight).openingComponent s.val (openingMeasurable_installed a flight s _)
        rows j (completedFrozenInput s reads v) =
      (G).precut.apply ((G).old j v) := by
  rw [openingComponent, ContinuousLinearMap.comp_apply,
    openingOld_source a flight s reads inputs _ labels split regroup]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
