import QG.Scalar.Integration.Shapes.RegisteredShapeAddresses
import QG.Scalar.Integration.Shapes.RegisteredShapeBands
import QG.Scalar.Integration.Shapes.RegisteredShapeDemand
import QG.Scalar.Integration.Shapes.RegisteredShapeEntry
import QG.Scalar.Integration.Shapes.RegisteredShapeLayout
import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.Integration.ClockLines.RegisteredLineActive
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads

/-! Allocate the original labelled shape grid on the stopped flight keys. The floor is
uniform in the flights. At a matching system the dyads become the quantitative family with
exactly these grids. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.ClockMargins
open QG.Scalar.Microscopic (packedRadialKeys PackedRadialKeys LivePartnerLayout)
open QG.Scalar.Microscopic.PhysicalShapeDyads (finitePatch residueRegions)
open QG.Scalar.Microscopic.PhysicalShapeGrid (Grid)
open QG.Scalar.Microscopic.PhysicalPolygonArmPatches (Index)
open QG.Scalar.Microscopic.PhysicalShapeDemand (dateValue)
open QG.Scalar.Microscopic.PhysicalPolygonDyadColours (colour ttBand)
open RegisteredClockBlocks (LineFlights)
open private eventually_setting_step from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {n period j first : ℕ} {hp : 0 < period} {δ : ℝ}

/-- The setting, parity, arm and exact terminal date of a labelled cell. -/
def labelRegion {active : ScalarModel.BH.IdleLaw.Setting → Prop}
    {h : ∀ l : Key active j, QG.Scalar.Microscopic.PackedRadialBins.Margin l.val.val}
    {K : ∀ l : Key active j, PackedRadialKeys l.val.val} :
    Label n h K → Index (Fin n × Key active j)
  | ⟨q, e, ⟨l, .inl (a, _)⟩⟩ => ((q, l), .live a, e.2)
  | ⟨q, e, ⟨l, .inr (a, t)⟩⟩ => ((q, l), .spent a (dateValue t), e.2)

/-- The dependent basis and all its retained bins in a single dyad. -/
structure Dyad (active : ScalarModel.BH.IdleLaw.Setting → Prop) (hp : 0 < period) (n j : ℕ) (δ : ℝ) where
  countable : Countable (Key active j)
  window : ∀ l : Key active j, QG.Scalar.Microscopic.PhysicalPolygonRows.Windows l.val.val
  margin : ∀ l : Key active j, QG.Scalar.Microscopic.PackedRadialBins.Margin l.val.val
  grid : Grid (finitePatch (colour hp j)) (δ * r j ^ (-1 / 2 : ℝ))
    (Label n margin (fun l => packedRadialKeys l.val.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos (margin l))))
  scale : δ ∈ Ioo 0 1
  region : Label n margin
    (fun l => packedRadialKeys l.val.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos (margin l))) →
      Index (Fin n × Key active j)
  region_eq : ∀ k, region k = labelRegion k

/-- Selection before registration. Only the predicate on setting triples
enters the label type, so installation can preserve even its basis choices. -/
structure Family (active : ScalarModel.BH.IdleLaw.Setting → Prop) (n first : ℕ) where
  period : ℕ
  positive : 0 < period
  scalarFloor : 100 ≤ first
  scale : Fin period → ℝ
  dyad : ∀ j, first ≤ j → Dyad active positive n j (scale (colour positive j))
  bands : ∀ s t : {v // active v}, first ≤ s.val.1 → first ≤ t.val.1 →
    s.val.1 ≠ t.val.1 → colour positive s.val.1 = colour positive t.val.1 →
      Disjoint (ttBand 1 1 s.val) (ttBand 1 1 t.val)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {H : Barrier} {sys : Canonical.BH.System w f J H}

def Dyad.installed (D : Dyad (Canonical.BH.IdleLaw.activeKey sys) hp n j δ) :
    QG.Scalar.Microscopic.PhysicalShapeDyads.Dyad sys hp n j δ :=
  ⟨D.countable, D.window, D.margin, D.grid, D.scale⟩

/-- Installation keeps every chosen grid point and radial key. -/
def Family.installed (D : Family (Canonical.BH.IdleLaw.activeKey sys) n first) :
    QG.Scalar.Microscopic.PhysicalShapeDyads.Family sys n where
  period := D.period
  positive := D.positive
  floor := first
  scalarFloor := D.scalarFloor
  scale := D.scale
  dyad j hj := (D.dyad j hj).installed
  bands := D.bands

variable {a : Canonical.BH.Pair J} {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra)

/-- Choose the scale prefactors before the clock floor, its optical
flights or the setting predicate. On that same tail the actual
stopped index satisfies the mass bound for every selected mesh. -/
theorem eventually_family (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} (P : LineFlights x (D.schedule N)),
      Nonempty (Family P.active n N) ∧
      ∀ t : P.Live, Nonempty (LivePartnerLayout (D.schedule N) t.val) ∧
        ∀ d : Mesh t.val, mass t.val (Driven.nearest
          ((t.val.2.1 - P.stopped t.val - d.partner - reserve t.val) / spacing t.val)) ≤ 2 * t.val.2.1 := by
  obtain ⟨period, hp, b, cap, apart⟩ := exists_bands
  have openGrid (i : Fin period) :=
    QG.Scalar.Microscopic.PhysicalShapeGrid.eventually_exists.{0}
      ((residueRegions period).region_open (i, .live 0, false))
      ((residueRegions period).region_nonempty (i, .live 0, false))
  choose scale small grid using openGrid
  have mesh₀ := (D.timing 0).2.2.2.2.2.2.1
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((eventually_setting_step _ mesh₀).and
    (eventually_layout.and (eventually_entry.and (eventually_all.mpr
      (fun i => grid i (42048 * n))))))
  obtain ⟨j₁, h₁⟩ := QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop b, eventually_ge_atTop j₀,
    eventually_ge_atTop j₁] with N hN hb h₀ hLive c x P
  have floor (t : P.Live) : N ≤ t.val.1 := (D.timing N).1.ge.trans (P.floor t)
  have point (j : ℕ) (hj : N ≤ j) :
      Nonempty (Dyad P.active hp n j (scale (colour hp j))) := by
    obtain ⟨step, _, _, fits⟩ := hj₀ j (h₀.trans hj)
    obtain ⟨inst, count⟩ := exists_keys (D.schedule N) j P.active (mesh₀.2.2 j).1 step (by
      intro t ht eq
      subst j
      exact ⟨ht.2.1, (P.grid ⟨t, ht⟩)⟩)
    let _ : Fintype (Key P.active j) := inst
    have bounds (l : Key P.active j) :=
      h₁ l.val.val (hLive.trans (floor l.val)) (P.band l.val)
    let h (l : Key P.active j) := (bounds l).2.1
    let K (l : Key P.active j) := packedRadialKeys l.val.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos (h l))
    have hr (l : Key P.active j) : reserve l.val.val ≤ 6 * r j := by
      exact (cap l.val.val (hb.trans (floor l.val)) (P.band l.val)).1.trans_eq
        (congrArg (fun k => 6 * r k) l.property)
    obtain ⟨G⟩ := fits (colour hp j) (Label n h K) (label_card_le n h K count hr)
    exact ⟨⟨inferInstance, fun l => (bounds l).1, h, G, small _, labelRegion, fun _ => rfl⟩⟩
  refine ⟨⟨⟨period, hp, hN, scale, fun j hj => (point j hj).some, ?_⟩⟩, ?_⟩
  · intro s t hs ht hne hc
    exact (apart _ _ (hb.trans hs) (hb.trans ht) hne hc).mono
      (cap s.val (hb.trans hs) (P.band s)).2 (cap t.val (hb.trans ht) (P.band t)).2
  · intro t
    obtain ⟨step, layout, entry, _⟩ := hj₀ t.val.1 (h₀.trans (floor t))
    exact ⟨layout (D.schedule N) t.val rfl (P.band t) (P.grid t).1 (mesh₀.2.2 _).1 step,
      fun d => entry t.val rfl (P.band t) d _ t.property.2.2.2.1.1⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
