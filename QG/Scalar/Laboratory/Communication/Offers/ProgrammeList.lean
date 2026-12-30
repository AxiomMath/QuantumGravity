import QG.Scalar.Laboratory.Communication.Offers.DatedRows
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Scalar.Laboratory.Communication.Offers.TrialOffers

/-! The finite entrance list at all main and supplementary meters is fixed
before the physical stock is prepared. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment
open ScalarModel ScalarModel.Lab Canonical.Timing StageLayout

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  (E : Equipment w (physicalS j) n)

private def mainMeter (s : Program) (l : Lab.Letter) : MeterWriter x.H :=
  ⟨(E.source s).ordinary, QG.Scalar.Laboratory.mainTag s,
    QG.Scalar.Laboratory.labPressedWriter E.D.toColumns (origin s) (origin_live s) l⟩

private def trialTest (z : Check) (direct : Bool) (writer : Iso x.H x.H) : MeterWriter x.H :=
  ⟨(E.trialMeter z direct).ordinary, ((E.trialGrid z).entrance direct).tag, writer⟩

private def standbyMeter (z : Check) (direct : Bool) (l : Lab.Letter) : MeterWriter x.H :=
  E.trialTest z direct (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns
    (station (if direct then 1 else 0)) (station_live _) l)

private def pairedMeter (z : Check) (direct : Bool) (l : Lab.Letter) : MeterWriter x.H :=
  let sender := z.site.trial == .sender
  E.trialTest z direct (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns
    (if direct then port sender .entry else side sender)
    (by cases direct <;> exact rail_live _) l)

private def memoryMeter (z : Check) (last : Bool) (l : Lab.Letter) : MeterWriter x.H :=
  E.trialTest z true (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns
    (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l)

private def recordMeter (z : Check) (last : Bool) (l : Flag) : MeterWriter x.H :=
  let sender := z.site.trial == .sender
  have h : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
    fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
  E.trialTest z true (QG.Scalar.Laboratory.labRecordWriter E.D.toColumns (writers sender) last h l)

/-- The writers retain the letter on the actual pressed or record rails.
Each entrance uses precisely its ordinary pilot spectrum. -/
def meters : Set (MeterWriter x.H) :=
  range (fun p : Program × Lab.Letter => E.mainMeter p.1 p.2) ∪
  range (fun p : Check × Bool × Lab.Letter => E.standbyMeter p.1 p.2.1 p.2.2) ∪
  range (fun p : Check × Bool × Lab.Letter => E.pairedMeter p.1 p.2.1 p.2.2) ∪
  range (fun p : Check × Bool × Lab.Letter => E.memoryMeter p.1 p.2.1 p.2.2) ∪
  range (fun p : Check × Bool × Flag => E.recordMeter p.1 p.2.1 p.2.2)

theorem meters_finite : E.meters.Finite := by
  let _ : Finite Preset := Fields.preset_finite
  let _ : Finite Program := Finite.of_injective (Sum.inl : Program → Preset) Sum.inl_injective
  let _ : Finite Check := Finite.of_injective (Sum.inr : Check → Preset) Sum.inr_injective
  unfold meters
  repeat' first | apply Set.Finite.union | exact finite_range _

def ordinaryRows : Set (Op x.H) := ⋃ T ∈ E.meters, T.rows n (physicalS j)

theorem ordinaryRows_compact : IsCompact E.ordinaryRows :=
  E.meters_finite.isCompact_biUnion fun T _ => T.compact _ _ E.positive

theorem ordinaryRows_norm : ∀ R ∈ E.ordinaryRows, ‖R‖ ≤ 1 := by
  intro R hR
  obtain ⟨T, _, h⟩ := mem_iUnion₂.mp hR
  exact T.norm_rows _ _ _ h

local instance : Finite Preset := Fields.preset_finite

/-- The original labelled kernel and the ordinary mixed columns from
the entire finite command table, with one projection requested for all. -/
def request (D : Labels x j) (hj : 2 ≤ j) (A : Envelopes) (d : Op x.H)
    (hs : IsSelfAdjoint d) (hd : ‖d‖ ≤ physicalS j) (τ : Preset → State x.H) : Request x.H j :=
  flightRequest D hj A d hs hd τ E.ordinaryRows_compact

variable (install : Program → State x.H)
  {t : ℝ} (ht : t ∈ Icc (-physicalS j) (4*physicalS j))

include ht in
theorem main_mem (s : Program) (l : Lab.Letter) (f : Flag) :
    (E.compared install s t).row l f ∈ E.ordinaryRows := by
  refine mem_iUnion₂.mpr ⟨E.mainMeter s l, ?_, MeterWriter.main (E.compared install s t) rfl ht l f⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(s,l), rfl⟩)))

include ht in
theorem standby_mem (z : Check) (b : Bool) (ρ : State x.H) (l : Lab.Letter) (f : Flag) :
    (E.standbyOffer install z b ρ t).compared.row l f ∈ E.ordinaryRows := by
  let o := E.standbyOffer install z b ρ t
  refine mem_iUnion₂.mpr ⟨E.standbyMeter z b l, ?_, MeterWriter.trial o.compared o.angle_eq ht l f⟩
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(z,b,l), rfl⟩)))

include ht in
theorem paired_mem (z : Check) (b : Bool) (ρ : State x.H) (l : Lab.Letter) (f : Flag) :
    (E.pairedOffer install z b ρ t).compared.row l f ∈ E.ordinaryRows := by
  let o := E.pairedOffer install z b ρ t
  refine mem_iUnion₂.mpr ⟨E.pairedMeter z b l, ?_, MeterWriter.trial o.compared o.angle_eq ht l f⟩
  exact Or.inl (Or.inl (Or.inr ⟨(z,b,l), rfl⟩))

include ht in
theorem memory_mem (z : Check) (last : Bool) (ρ : State x.H) (l : Lab.Letter) (f : Flag) :
    (E.memoryOffer install z last ρ t).compared.row l f ∈ E.ordinaryRows := by
  let o := E.memoryOffer install z last ρ t
  refine mem_iUnion₂.mpr ⟨E.memoryMeter z last l, ?_, MeterWriter.trial o.compared o.angle_eq ht l f⟩
  exact Or.inl (Or.inr ⟨(z,last,l), rfl⟩)

include ht in
theorem record_mem (z : Check) (last : Bool) (ρ : State x.H) (l : Flag) (f : Option Flag) :
    (E.recordOffer install z last ρ t).compared.row l f ∈ E.ordinaryRows := by
  let o := E.recordOffer install z last ρ t
  refine mem_iUnion₂.mpr ⟨E.recordMeter z last l, ?_, MeterWriter.trial o.compared o.angle_eq ht l f⟩
  exact Or.inr ⟨(z,last,l), rfl⟩

end QG.Scalar.Measurements.Laboratory.Equipment
