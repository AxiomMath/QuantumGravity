import QG.Scalar.Integration.Shapes.RegisteredShapeRawResponse

/-! Exact action on the stationary opening, for the original orientation
and every stored partner including the vacant one. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (Live RecoilSpace fieldContinued travelling)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryLink (FeedInputs source)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {H : Barrier}
    {sys : Canonical.BH.System w f J H} {a : Canonical.BH.Inputs sys}
    {b : Radius} {p : Body.Calibration b} {cal : IncidentCalibration.OnInputs a}
    {S : Family sys} (inputs : ∀ k : Live sys, FeedInputs (p := p) cal S k) (k : Live sys)

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot
local notation "O" => S.table.atKey k
local notation "U" => inputs k
local notation "ν" => (O).frame.μ.prod (volume : Measure Four)

/-- The response uses the selected admission, walk, exit and bodies.
The completed old labels and the lifted input do not enter. -/
def sourceResponse : SlotResponse x.H (O).frame.μ (O).orient :=
  rawResponse (U).admission (O).transport (U).exit.Z (U).exit.resolve.1
    (U).bodies.C (U).bodies.axis (U).partner.axis

def sourceKernel (z : Slot) (e : Signs) (j : Fin (O).orient) (q : Mat3 × Four) : Op x.H :=
  responseKernel (U).admission (O).transport (U).exit.Z
    (U).bodies.C (U).bodies.axis (U).partner.axis z e j q

theorem sourceResponse_ae (z : Slot) (e : Signs) (j : Fin (O).orient) (u : RecoilSpace x.H) :
    ⇑(sourceResponse inputs k z e j u) =ᵐ[ν] fun q => sourceKernel inputs k z e j q (u q.2) :=
  rawResponse_ae (U).admission (O).transport (U).exit.Z (U).exit.resolve.1
    (U).bodies.C (U).bodies.axis (U).partner.axis z e j u

variable [∀ k : Live sys, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
    [∀ k : Live sys, SFinite (a.released.placement (r k.val.1)).labelMeasure]
    (reads : ∀ j (hj : sys.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "G" => source reads inputs k

/-- Interchanging the two finite sums restores the prescribed order,
first orientations, then body labels, then the common translation. -/
theorem sourceKernel_sum (v : x.H.E) (z : Slot) (e : Signs) (q : Mat3 × Four) :
    (∑ j, sourceKernel inputs k z e j q ((G).precut.apply ((G).old j v) q.2)) =
      fieldContinued G v q.1 e z q.2 := by
  simp only [sourceKernel, responseKernel, sum_apply, rawPlace_installed reads inputs k]
  rw [Finset.sum_comm, fieldContinued, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [travelling, map_sum, map_sum]
  rfl

theorem sourceResponse_sum (v : x.H.E) (z : Slot) (e : Signs) :
    ∀ᵐ q ∂ν, (∑ j, sourceResponse inputs k z e j ((G).precut.apply ((G).old j v)) q) =
      fieldContinued G v q.1 e z q.2 := by
  filter_upwards [ae_all_iff.mpr (fun j => sourceResponse_ae inputs k z e j
    ((G).precut.apply ((G).old j v)))] with q h
  exact (Finset.sum_congr rfl fun j _ => h j).trans (sourceKernel_sum inputs k reads v z e q)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
