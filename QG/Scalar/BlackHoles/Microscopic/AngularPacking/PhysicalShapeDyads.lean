import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalQuantitativeShapes
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonFocusSeparation

/-! A finite residue allocation of the dyad charts, with the same
quantitative inner width at every setting of a dyad. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.PolygonView
open QG.ScalarModel.BH.IdleLaw (Shape41 Packed)
open QG.Canonical.BH.IdleLaw (Live)

namespace QG.Scalar.Microscopic.PhysicalShapeDyads

open PhysicalShapeDemand (LiveKey Label)
open PhysicalShapeGrid (Grid)
open PhysicalPolygonArmPatches (Allocation)
open PhysicalPolygonDyadColours (colour ttBand)
open PhysicalPolygonFocusSeparation (Separated TTEnergyIn)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F}

/-- Two fixed open regions per residue. One supplies the dyad's
finite labels and the other provides the countable reserve. -/
def residueRegions (period : ℕ) : Allocation (Fin period) PhysicalPolygonPoles.positivePatch :=
  PhysicalPolygonArmPatches.allocate _ PhysicalPolygonPoles.positivePatch_open
    PhysicalPolygonPoles.positivePatch_nonempty (fun _ hy => PhysicalPolygonPoles.positivePatch_axis_pos hy)

abbrev finitePatch {period : ℕ} (q : Fin period) : Set Shape41 := (residueRegions period).live q 0 false
abbrev reservePatch {period : ℕ} (q : Fin period) : Set Shape41 := (residueRegions period).live q 0 true

variable {period : ℕ} (hp : 0 < period)

private theorem patches_disjoint (q : Fin period) :
    Disjoint (finitePatch q) (reservePatch q) :=
  (residueRegions period).region_disjoint (by simp)

/-- For one dyad, keep the grid and exact spectral basis jointly with
the physical margins. The widths depend only on the finite residue. -/
structure Dyad (B : QG.Canonical.BH.System w f J F) (hp : 0 < period) (copies j : ℕ) (δ : ℝ) where
  countable : Countable (LiveKey B j)
  window : ∀ l : LiveKey B j, PhysicalPolygonRows.Windows l.val.val
  margin : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val
  grid : Grid (finitePatch (colour hp j)) (δ * r j ^ (-1 / 2 : ℝ))
    (Label copies margin (fun l => packedRadialKeys l.val.val (PackedRadialBins.reserve_pos (margin l))))
  scale : δ ∈ Ioo 0 1

/-- The actual live settings on sufficiently large dyads admit these
charts and their common cell radii, with finitely many positive scale
constants independent of the settings and dates. -/
theorem eventually_dyads (hS : mesh B.clock.s) (copies : ℕ) :
    ∃ δ : Fin period → ℝ, ∀ᶠ j : ℕ in atTop, Nonempty (Dyad B hp copies j (δ (colour hp j))) := by
  have hgrid (q : Fin period) := PhysicalShapeDemand.eventually_exists_grid (B := B) hS copies
    ((residueRegions period).region_open (q, .live 0, false)) ((residueRegions period).region_nonempty (q, .live 0, false))
  choose δ hδ hG using hgrid
  refine ⟨δ, ?_⟩
  filter_upwards [eventually_all.mpr hG, PhysicalShapeDemand.eventually_label_card_le (B := B) hS copies,
    PackedRadialBins.eventually_margin (B := B), PhysicalPolygonRows.eventually_windows (B := B)]
    with j hj hcount hm hw
  obtain ⟨inst, _⟩ := hcount
  let _ := inst
  let margin (l : LiveKey B j) := hm l.val l.property
  obtain ⟨G⟩ := hj (colour hp j) margin (fun l => packedRadialKeys l.val.val
    (PackedRadialBins.reserve_pos (margin l)))
  exact ⟨⟨inferInstance, fun l => hw l.val l.property, margin, G, hδ (colour hp j)⟩⟩

namespace Dyad

variable {hp} {copies j : ℕ} {δ : ℝ} (D : Dyad B hp copies j δ)

private def reserveAllocation : Allocation (Fin copies × LiveKey B j) (reservePatch (colour hp j)) := by
  letI := D.countable
  exact PhysicalPolygonArmPatches.allocate _
    ((residueRegions period).region_open ((colour hp j), .live 0, true))
    ((residueRegions period).region_nonempty ((colour hp j), .live 0, true))
    (fun _ hy => PhysicalPolygonPoles.positivePatch_axis_pos ((residueRegions period).region_subset _ hy))

include D in
private theorem half_radius_lt : (δ * r j ^ (-1 / 2 : ℝ)) / 2 < r j ^ (-1 / 2 : ℝ) :=
  (half_lt_self D.grid.radius_pos).trans (PhysicalShapeGrid.radius_lt D.scale.2 j)

local notation "hFin" => Allocation.region_subset (residueRegions period) (colour hp j, Arm.live 0, false)
local notation "hRes" => Allocation.region_subset (residueRegions period) (colour hp j, Arm.live 0, true)
local notation "hSep" => patches_disjoint (colour hp j)
local notation "R" => reserveAllocation D

/-- The exact retained radial packing on any one of the dyad's copies. -/
def packed (q : Fin copies) (l : LiveKey B j) : Packed l.val.val :=
  PhysicalQuantitativeShapes.packed D.grid R hFin hRes hSep (half_radius_lt D) q l

/-- The exact signed polygon chart on the Haar law of the opening. -/
def chart {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (l : LiveKey B j) :
    Chart l.val.val μ PhysicalPolygonMirror.shape := by
  letI := D.countable
  exact PhysicalQuantitativeShapes.chart D.grid R hFin hRes hSep hμ q l (D.window l)

/-- Both shape families on that chart, including all canonical dates. -/
def shapes {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (l : LiveKey B j) :
    Shapes (D.chart hμ q l) (D.packed q l) := by
  letI := D.countable
  exact PhysicalQuantitativeShapes.shapes D.grid R hFin hRes hSep (half_radius_lt D) hμ q l (D.window l)

theorem readsTT {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (l : LiveKey B j) :
    PhysicalPolygonOccupationScreen.ReadsTT (D.chart hμ q l) :=
  PhysicalPolygonOccupationScreen.readsTT_of_read _ (fun _ => rfl)

/-- The entire chart stays in the one signed residue patch, including
the portion devoted to all countable dates. -/
theorem patch_subset {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (l : LiveKey B j) :
    (D.chart hμ q l).patch ⊆ (residueRegions period).patch (colour hp j) := by
  let A := PhysicalQuantitativeShapes.allocation D.grid R hFin hRes hSep
  have hs : A.positive (q, l) ⊆ (residueRegions period).positive (colour hp j) := by
    apply iUnion_subset
    intro a
    apply iUnion_subset
    intro e
    exact (PhysicalShapeAtlas.region_subset D.grid PhysicalQuantitativeShapes.regionOf R
      hFin hRes hSep _ _).trans (union_subset ((residueRegions period).live_subset_positive _ _ _)
        ((residueRegions period).live_subset_positive _ _ _))
  rintro y (hy | hy)
  · exact Or.inl (hs hy)
  · exact Or.inr (hs hy)

/-- Different settings or independent copies within a single dyad
have disjoint full signed charts. -/
theorem patch_disjoint {μ ν : Measure Mat3} (hμ : uniformFrames μ) (hν : uniformFrames ν)
    {q q' : Fin copies} {l l' : LiveKey B j} (hkey : (q, l) ≠ (q', l')) :
    Disjoint (D.chart hμ q l).patch (D.chart hν q' l').patch :=
  (PhysicalQuantitativeShapes.allocation D.grid R hFin hRes hSep).patch_disjoint hkey

end Dyad

/-- The physical dyad family and TT band separation share the same
residue period and a common lower cutoff. -/
structure Family (B : QG.Canonical.BH.System w f J F) (copies : ℕ) where
  period : ℕ
  positive : 0 < period
  floor : ℕ
  scalarFloor : 100 ≤ floor
  scale : Fin period → ℝ
  dyad : ∀ j, floor ≤ j → Dyad B positive copies j (scale (colour positive j))
  bands : ∀ s t : Live B, floor ≤ s.val.1 → floor ≤ t.val.1 →
    s.val.1 ≠ t.val.1 → colour positive s.val.1 = colour positive t.val.1 →
      Disjoint (ttBand 1 1 s.val) (ttBand 1 1 t.val)

/-- Choose one family for the actual settings and fixed number of
copies, with the exact physical TT band at every late key. -/
theorem exists_family (hS : mesh B.clock.s) (copies : ℕ) : Nonempty (Family B copies) := by
  obtain ⟨period, hp, N, hband⟩ :=
    PhysicalPolygonDyadColours.exists_live_residue_disjoint (B := B)
      (lo := 1) (hi := 1) zero_lt_one zero_lt_one
  obtain ⟨δ, hδ⟩ := eventually_dyads hp hS copies
  obtain ⟨N', hD⟩ := eventually_atTop.mp hδ
  refine ⟨⟨period, hp, max 100 (max N N'), le_max_left _ _, δ, ?_, ?_⟩⟩
  · intro j hj
    exact Classical.choice (hD j ((le_max_right N N').trans ((le_max_right 100 _).trans hj)))
  · intro s t hs ht hne hc
    exact hband s t ((le_max_left N N').trans ((le_max_right 100 _).trans hs))
      ((le_max_left N N').trans ((le_max_right 100 _).trans ht)) hne hc

namespace Family

variable {copies : ℕ} (A : Family B copies)

abbrev Late := {l : Live B // A.floor ≤ l.val.1}

private abbrev key (s : A.Late) : LiveKey B s.val.val.1 := ⟨s.val, rfl⟩

/-- The chart at each late key of the same family. -/
def chart {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (s : A.Late) :
    Chart s.val.val μ PhysicalPolygonMirror.shape :=
  (A.dyad s.val.val.1 s.property).chart hμ q (A.key s)

/-- The packed clock at that key, with the same dyad and copy. -/
def packed (q : Fin copies) (s : A.Late) : Packed s.val.val :=
  (A.dyad s.val.val.1 s.property).packed q (A.key s)

def shapes {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (s : A.Late) :
    Shapes (A.chart hμ q s) (A.packed q s) :=
  (A.dyad s.val.val.1 s.property).shapes hμ q (A.key s)

theorem readsTT {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (s : A.Late) :
    PhysicalPolygonOccupationScreen.ReadsTT (A.chart hμ q s) :=
  (A.dyad _ s.property).readsTT hμ q (A.key s)

theorem scalarClockBand {μ : Measure Mat3} (hμ : uniformFrames μ) (q : Fin copies) (s : A.Late) :
    PhysicalPolygonOccupationScreen.ScalarClockBand (A.chart hμ q s) :=
  PhysicalPolygonOccupationScreen.scalarClockBand_of_index _ (A.scalarFloor.trans s.property)

private theorem same_dyad_disjoint {μ ν : Measure Mat3}
    (hμ : uniformFrames μ) (hν : uniformFrames ν) (q : Fin copies) {s t : A.Late}
    (hst : s ≠ t) (hj : s.val.val.1 = t.val.val.1) :
    Disjoint (A.chart hμ q s).patch (A.chart hν q t).patch := by
  let j := s.val.val.1
  let l : LiveKey B j := A.key s
  let l' : LiveKey B j := ⟨t.val, hj.symm⟩
  let D := A.dyad j s.property
  have hbranch (k : ℕ) (hk : A.floor ≤ k) (hl : t.val.val.1 = k) :
      (A.chart hν q t).patch = ((A.dyad k hk).chart hν q ⟨t.val, hl⟩).patch := by
    subst k
    rfl
  have he : (A.chart hν q t).patch = (D.chart hν q l').patch :=
    hbranch j s.property hj.symm
  rw [he]
  exact D.patch_disjoint hμ hν (fun h =>
    hst (Subtype.ext (congrArg (fun z => z.2.val) h)))

/-- Distinct physical settings are separated in the literal occupied
support: by disjoint full shape windows or by the ordered TT energy. -/
theorem separated {μ ν : Measure Mat3} (hμ : uniformFrames μ) (hν : uniformFrames ν)
    (q : Fin copies) {s t : A.Late} (hst : s ≠ t) :
    Separated (A.chart hμ q s) (A.chart hν q t) := by
  by_cases hj : s.val.val.1 = t.val.val.1
  · exact Or.inl (A.same_dyad_disjoint hμ hν q hst hj)
  by_cases hcolour : colour A.positive s.val.val.1 = colour A.positive t.val.val.1
  · exact Or.inr ⟨_, _, PhysicalPolygonFocusSeparation.ttBand_one _,
      PhysicalPolygonFocusSeparation.ttBand_one _, A.bands s.val t.val s.property t.property hj hcolour⟩
  · exact Or.inl (((residueRegions A.period).patch_disjoint hcolour).mono
      ((A.dyad _ s.property).patch_subset hμ q (A.key s))
      ((A.dyad _ t.property).patch_subset hν q (A.key t)))

end Family

end QG.Scalar.Microscopic.PhysicalShapeDyads
