import QG.Scalar.Integration.Emission.RegisteredPhysicalPolygonRead
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction

/-! Recover the actual packed travelling coordinates from the physical
placement equations, including every key in the strong output sum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BH.IdleLaw (Opening Feed Live Table Placement Chart fieldContinued places)
open QG.Scalar.Integration (PhysicalPolygonReadData PackedTravellingCoefficients PhysicalPolygonPackedAction)

namespace QG.Scalar.Microscopic.PhysicalPackedLinkAction

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}

section Opening

variable {s : IdleLaw.Setting} {P : Opening B s}
  (G : Feed p P) (K : PhysicalPolygonReadData P)

/-- The literal placed output determines its packed coordinate by the
insertion adjoint. Each travelling representative is the `L²` class of
the actual continued incident. -/
theorem travelling_of_places {v out : x.H.E} (h : places G K.read v out) :
    let slots : K.Slots := K.insertion.put.toContinuousLinearMap.adjoint out
    K.insertion.put slots = out ∧ PackedTravellingCoefficients K G v slots := by
  intro slots
  have hput : K.insertion.put slots = out := h.1
  refine ⟨hput, ?_⟩
  intro z
  filter_upwards [h.2 z] with g hg
  obtain ⟨u, hu, hcoeff⟩ := hg
  let h₂ (a : QG.Canonical.PartnerFrame.Signs) : MemLp (fieldContinued G v g a z) 2 volume :=
    (Lp.memLp (u a)).ae_eq (hu a)
  have hclass (a : QG.Canonical.PartnerFrame.Signs) : (h₂ a).toLp _ = u a :=
    Lp.ext ((h₂ a).coeFn_toLp.trans (hu a).symm)
  refine ⟨h₂, ?_⟩
  simp_rw [hclass, hput]
  exact hcoeff

end Opening

variable {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T} {L : Chart D}
  (source : ∀ key : Live B, Feed p (T.atKey key))
  (polygon : ∀ key : Live B, PhysicalPolygonReadData (T.atKey key))

/-- The placement action on the original positive spectrum gives the packed action on the
same strong sum and with the same incident arguments. -/
theorem of_actionLaw (h : PhysicalEmissionAction.ActionLaw D L source (fun s => (polygon s).read)) :
    PhysicalPolygonPackedAction D L source polygon := by
  intro j v hv
  obtain ⟨out, hsum, hplace⟩ := h j v hv
  let slots (key : Live B) : (polygon key).Slots :=
    (polygon key).insertion.put.toContinuousLinearMap.adjoint (out key)
  refine ⟨slots, ?_, fun key => (travelling_of_places (source key) (polygon key) (hplace key)).2⟩
  exact hsum.congr_fun (fun key =>
    (travelling_of_places (source key) (polygon key) (hplace key)).1)

end QG.Scalar.Microscopic.PhysicalPackedLinkAction
