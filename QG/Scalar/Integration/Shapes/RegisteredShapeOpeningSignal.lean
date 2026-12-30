import QG.Scalar.Integration.Shapes.RegisteredShapeSourceResponse
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningComponent
import QG.Scalar.Integration.Shapes.RegisteredFrameMeasure

/-! Four continued signals on the unregistered release. The original
responses and the finite section read use the same ket ordering. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open Canonical.BH.IdleLaw (Live RecoilSpace fieldContinued)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryLink (FeedInputs source)
open RegisteredEmission.ShapeGrid (SlotResponse sourceResponse sourceResponse_sum)

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {s : Schedule}
    (P : LineFlights x s) (t : IdleLaw.Setting)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : P.openingMeasurable t μ)
    {n : ℕ} (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    {ν : Measure Mat3} (R : SlotResponse x.H ν n)

local notation "release" => μ.prod (volume : Measure Four)
local notation "frames" => ν.prod (volume : Measure Four)

/-- The signed input to the recoil transform, with both finite sums
taken coherently prior to the radial cuts. -/
def openingSignal (z : Slot) (e : Signs) :
    Lp x.H.E 2 release →L[ℂ] Lp x.H.E 2 frames :=
  ∑ j, (R z e j).comp (P.openingComponent t h rows j)

theorem openingSignal_ae (z : Slot) (e : Signs) (u : Lp x.H.E 2 release) :
    ⇑(P.openingSignal t h rows R z e u) =ᵐ[frames] fun q =>
      ∑ j, R z e j (P.openingComponent t h rows j u) q := by
  rw [openingSignal, sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => R z e j (P.openingComponent t h rows j u))] with q hq
  simpa only [ContinuousLinearMap.comp_apply, Finset.sum_apply] using hq

variable {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
    {sys : Canonical.BH.System w f J H} {a : Canonical.BH.Inputs sys}
    {b : Radius} {p : Body.Calibration b} {cal : Canonical.IncidentCalibration.OnInputs a}
    {S : Family sys} (inputs : ∀ k : Canonical.BH.IdleLaw.Live sys, FeedInputs (p := p) cal S k) (k : Canonical.BH.IdleLaw.Live sys)
    [∀ k : Canonical.BH.IdleLaw.Live sys, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
    [∀ k : Canonical.BH.IdleLaw.Live sys, SFinite (a.released.placement (r k.val.1)).labelMeasure]
    (reads : ∀ j (hj : sys.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "G" => source reads inputs k
local notation "O" => S.table.atKey k

/-- For comparison, the original flight can live on a different
realization with this same Hilbert carrier. -/
theorem sum_at_source (hν : uniformFrames ν)
    (response : SlotResponse x.H ν (O).orient)
    (same : HEq response (sourceResponse inputs k)) (v : x.H.E) (z : Slot) (e : Signs) :
    ∀ᵐ q ∂frames, (∑ j, response z e j ((G).precut.apply ((G).old j v)) q) =
      fieldContinued G v q.1 e z q.2 := by
  have hμ := uniformFrames_unique hν (O).frame.uniform
  subst ν
  rw [eq_of_heq same]
  exact sourceResponse_sum inputs k reads v z e

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
