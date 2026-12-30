import QG.Scalar.Integration.ClockLines.RegisteredLinePlacedSource
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

/-! The pure-pair translation law for the unmodulated release fibre. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.BH (bandProject)
open Canonical.SpatialInput (translate)
open Scattering (RadialMotion)
open private pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {J : ℝ} (Z : RegisteredClockBlocks) (j : ℕ)

local notation "X" => (elementaryInputs c).witness
local notation "putPair" => (fun (u : completedHilbert.E) (a : Z.line.H.E) =>
  Z.put j ((Z.join j).pair u a))

variable (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    (K : LineSplit c (bandProject d j)) {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

variable {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))}
    (e : K.positive.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ R.rangeᗮ))
    (hrev : MeasurePreserving Front.reverse μ μ)

/-- Translation of the placed pair uses the same input as the
centre shift of the unmodulated release fibre. -/
theorem LineSplit.pureShift
    (norm : ∀ u, ‖R u‖ = ‖bandProject d j u‖)
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (shift : ∀ Y u, ∀ᵐ q ∂ν, R (translate X Y u) q = R u (q.1, q.2 - Y))
    (puts : K.PurePuts Z j d e hrev)
    {P : LineFlights (elementaryInputs c).witness Z.s} (A : Z.LineSource P μ j)
    (fibre : ∀ u, ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => A.fibre u (q.1, t, q.2))
        =ᵐ[ν] ⇑(lineUnwind Z.s j d.C R (lineAdditional e) u t)) :
    ∀ Y u, ∃ z, (∀ a, translate X Y (putPair u a) = putPair z a) ∧
      ∀ᵐ p : ReleaseIndex ∂release, A.fibre z p = A.fibre u (p.1, p.2.1, p.2.2 - Y) := by
  let f (v : completedHilbert.E) : ReleaseIndex → completedHilbert.E :=
    (A.gram.measurable v).mk (A.fibre v)
  have hMeas (v : completedHilbert.E) : StronglyMeasurable (f v) :=
    (A.gram.measurable v).stronglyMeasurable_mk
  have hRep (v : completedHilbert.E) : A.fibre v =ᵐ[release] f v :=
    (A.gram.measurable v).ae_eq_mk
  have hFibre (v : completedHilbert.E) : ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => f v (q.1, t, q.2))
        =ᵐ[ν] ⇑(lineUnwind Z.s j d.C R (lineAdditional e) v t) := by
    have hSlice : ∀ᵐ t : ℝ ∂volume,
        (fun q : Front.Fine × Space3 => A.fibre v (q.1, t, q.2))
          =ᵐ[ν] (fun q => f v (q.1, t, q.2)) :=
      Measure.ae_ae_of_ae_prod
        ((lineAgeInsert_preserving μ).quasiMeasurePreserving.ae (hRep v))
    filter_upwards [hSlice, fibre v] with t ht hv
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm ht) hv
  intro Y u
  have hc (E : Set ℝ) (hE : MeasurableSet E) : Commute (translate X Y) (d.C.P E) :=
    ContinuousLinearMap.ext (events (.spatial (c.length • Y)) E hE).symm
  obtain ⟨z, hz, hg⟩ := K.transport Z j d e (translate X Y)
    (LinearIsometryEquiv.refl ℂ completedHilbert.E) id (MeasurePreserving.id μ)
    (LinearIsometryEquiv.refl ℝ Space3) Y norm (fun _ => rfl) (lineTranslate_onto X Y)
    (lineSpatialShift_original Y (shift Y)) hc (lineTranslate_mate X Y)
    puts.reversal (puts.shift Y) hMeas hFibre u
  refine ⟨z, hz, ?_⟩
  filter_upwards [hRep z, hg, (pullCentre_preserving μ Y).quasiMeasurePreserving.ae (hRep u)]
    with p hz' hp hu
  exact hz'.trans (hp.trans hu.symm)

end QG.Scalar.Integration.RegisteredClockBlocks
