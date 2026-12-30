import QG.Scalar.Integration.Shapes.RegisteredShapeGrid
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyShapes

/-! The finite label allocation on the flight keys in the original Fock
space. The label projections are those of PhysicalQuantitativeShapes,
so the fitted opening will use these same cells, including the reserve. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Dyad

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic (PackedRadialKeys packedRadialKeys packingTaper packingTaper_window)
open QG.Scalar.Microscopic.PhysicalShapeDemand (Date BinLabel dateValue)
open QG.Scalar.Microscopic.PhysicalShapeDyads (finitePatch reservePatch residueRegions)
open QG.Scalar.Microscopic.PhysicalPolygonArmPatches (Allocation Index)
open QG.Scalar.Microscopic.PhysicalPolygonDyadColours (colour)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PackedShapeDigits (SignedPackets)
open private patches_disjoint from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {active : ScalarModel.BH.IdleLaw.Setting → Prop} {period n j : ℕ} {hp : 0 < period}
    {δ : ℝ} (D : Dyad active hp n j δ)

private abbrev radial (l : Key active j) : PackedRadialKeys l.val.val :=
  packedRadialKeys l.val.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos (D.margin l))

local notation "regions" => residueRegions period
local notation "i₀" => colour hp j
local notation "front" => Allocation.region_subset regions (i₀, Arm.live 0, false)
local notation "back" => Allocation.region_subset regions (i₀, Arm.live 0, true)
local notation "apart" => patches_disjoint i₀

private def extra : Allocation (Fin n × Key active j) (reservePatch i₀) := by
  letI := D.countable
  exact QG.Scalar.Microscopic.PhysicalPolygonArmPatches.allocate _
    ((regions).region_open (i₀, .live 0, true))
    ((regions).region_nonempty (i₀, .live 0, true))
    (fun _ hy => QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch_axis_pos (back hy))

def allocation : Allocation (Fin n × Key active j) QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch :=
  QG.Scalar.Microscopic.PhysicalShapeAtlas.allocate D.grid D.region D.extra front back apart
    (fun _ hy => QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch_axis_pos hy)

variable (q : Fin n) (l : Key active j)

private def liveGrid (a : Fin 2) (odd : Bool) :
    QG.Scalar.Microscopic.PhysicalShapeGrid.Grid (D.allocation.live (q, l) a odd)
      (δ * r j ^ (-1 / 2 : ℝ) / 2) (BinLabel (D.margin l) (D.radial l)) :=
  QG.Scalar.Microscopic.PhysicalShapeAtlas.innerGrid D.grid D.region D.extra front back apart _
    ⟨fun d => (q, (false, odd), ⟨l, .inl (a, d)⟩), by intro b d h; simpa using h⟩ (fun _ => D.region_eq _)

private def spentGrid (a : Fin 3) (odd : Bool) (t : Date j) :
    QG.Scalar.Microscopic.PhysicalShapeGrid.Grid (D.allocation.spent (q, l) a odd (dateValue t))
      (δ * r j ^ (-1 / 2 : ℝ) / 2) Unit :=
  QG.Scalar.Microscopic.PhysicalShapeAtlas.innerGrid D.grid D.region D.extra front back apart _
    ⟨fun _ => (q, (false, odd), ⟨l, .inr (a, t)⟩), fun _ _ _ => Subsingleton.elim _ _⟩
    (fun _ => D.region_eq _)

include D in
private theorem radius :
    δ * r j ^ (-1 / 2 : ℝ) / 2 < r l.val.val.1 ^ (-1 / 2 : ℝ) :=
  ((half_lt_self D.grid.radius_pos).trans (QG.Scalar.Microscopic.PhysicalShapeGrid.radius_lt D.scale.2 j)).trans_eq
    (congrArg (fun k => r k ^ (-1 / 2 : ℝ)) l.property.symm)

def packed : Packed l.val.val :=
  let R := D.radial l
  let grid := D.liveGrid q l 0 false
  QG.Scalar.Microscopic.PackedRadialBins.toPacked (D.margin l) packingTaper packingTaper_window
    (fun k => R.vector k) (fun k => Lp.memLp (R.vector k))
    (fun k => ⟨R.eigenvalue k, (R.interval k).1, R.cutoff k⟩) R.unit R.full
    (fun b d => (grid.digit ⟨b, d⟩).wave) (grid.boxes (D.radius l))

/-- Direct use of the uniform frame law, without choosing an opening. -/
def chart : Chart l.val.val frameHaar QG.Scalar.Microscopic.PhysicalPolygonMirror.shape := by
  letI := D.countable
  exact QG.Scalar.Microscopic.PhysicalPolygonCarrier.chart D.allocation (q,l) (D.window l) frameHaar_uniform

private def patches : QG.Scalar.Microscopic.PackedShapeDigits.PhysicalPatches (D.chart q l) (D.packed q l) := by
  letI := D.countable
  apply D.allocation.physicalPatches (q,l) _ _ rfl rfl rfl rfl rfl _
    (QG.Scalar.Microscopic.PhysicalPolygonDyadColours.packed_pulse_subset _)
  intro y hy ζ hζ
  exact QG.Scalar.Microscopic.PhysicalPolygonChart.chart_hasCoordinates D.allocation (q,l) (D.window l)
    frameHaar QG.Scalar.Microscopic.PhysicalPolygonCentredMeasure.density
    (fun _ hy => QG.Scalar.Microscopic.PhysicalPolygonCentredMeasure.density_pos
      ((D.allocation.positive_subset (q,l)).trans QG.Scalar.Microscopic.PhysicalPolygonPoles.positivePatch_subset) hy)
    (QG.Scalar.Microscopic.PhysicalPolygonCarrier.measureIdentity D.allocation (q,l) (D.window l) frameHaar_uniform)
    (Or.inl hy) hζ

private theorem mirror {i : Index (Fin n × Key active j)} {y : Shape41}
    (hy : y ∈ D.allocation.region i) : QG.Scalar.Microscopic.PhysicalPolygonMirror.mirror y = -y :=
  QG.Scalar.Microscopic.PhysicalPolygonMirror.mirror_eq_neg
    ((D.allocation.base_positive y (D.allocation.region_subset i hy)).ne')

private def live (a : Fin 2) (odd : Bool) :
    SignedPackets (D.chart q l) (BinLabel (D.margin l) (D.radial l))
      (D.allocation.live (q,l) a odd) :=
  (D.liveGrid q l a odd).signedPackets _
    (fun _ hy => Or.inl (D.allocation.live_subset_positive _ _ _ hy))
    (fun _ hy => D.mirror hy) (D.radius l)

private def dated (a : Fin 3) (odd : Bool) (t : Date j) :
    SignedPackets (D.chart q l) Unit (D.allocation.spent (q,l) a odd (dateValue t)) :=
  (D.spentGrid q l a odd t).signedPackets _
    (fun _ hy => Or.inl (D.allocation.spent_subset_positive _ _ _ _ hy))
    (fun _ hy => D.mirror hy) (D.radius l)

private def spent (a : Fin 3) (odd : Bool) (t : Option ℕ) :
    SignedPackets (D.chart q l) Unit (D.allocation.spent (q,l) a odd t) :=
  if ht : ∃ b : Date j, dateValue b = t then
    ht.choose_spec ▸ D.dated q l a odd ht.choose
  else
    Classical.choice (QG.Scalar.Microscopic.PackedShapeDigits.exists_signedPackets _ Unit
      (D.allocation.region_open _) (D.allocation.region_nonempty _)
      (fun _ hy => Or.inl (D.allocation.spent_subset_positive _ _ _ _ hy)))

def shapes : Shapes (D.chart q l) (D.packed q l) :=
  QG.Scalar.Microscopic.PackedShapeDigits.shapesOfPackets _ (D.patches q l) (D.live q l) (D.spent q l)

/-- At positive depth retain every date, arm, sign and bin of the initial family. -/
def chain (d : Mesh l.val.val) : QG.Scalar.Microscopic.PhysicalPolygonCopyShapes.Chain d (D.shapes q l) :=
  QG.Scalar.Microscopic.PhysicalPolygonCopyShapes.chain (D.patches q l) (D.live q l) (D.spent q l) d

theorem patch_subset :
    (D.chart q l).patch ⊆ (regions).patch i₀ := by
  have pos : D.allocation.positive (q,l) ⊆ (regions).positive i₀ := by
    apply iUnion_subset
    intro a
    apply iUnion_subset
    intro odd
    exact (QG.Scalar.Microscopic.PhysicalShapeAtlas.region_subset D.grid D.region D.extra front back apart _ _).trans
      (union_subset ((regions).live_subset_positive _ _ _) ((regions).live_subset_positive _ _ _))
  rintro y (hy | hy)
  · exact Or.inl (pos hy)
  · exact Or.inr (pos hy)

/-- At installation every label uses the original region. Eliminating the
pointwise routing equality also identifies the countably many reserve cells. -/
theorem installed_key {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {H : Barrier} {sys : Canonical.BH.System w f J H}
    (E : Dyad (Canonical.BH.IdleLaw.activeKey sys) hp n j δ)
    (l : Key (Canonical.BH.IdleLaw.activeKey sys) j) :
    E.chart q l = E.installed.chart frameHaar_uniform q l ∧
    E.packed q l = E.installed.packed q l ∧
    HEq (E.shapes q l) (E.installed.shapes frameHaar_uniform q l) := by
  rcases E with ⟨countable, window, margin, grid, scale, tag, htag⟩
  have eq : tag = QG.Scalar.Microscopic.PhysicalQuantitativeShapes.regionOf (B := sys) := by
    funext k
    rw [htag]
    rcases k with ⟨a, e, l, (⟨b, i⟩ | ⟨b, t⟩)⟩ <;> rfl
  subst tag
  exact ⟨rfl, rfl, HEq.rfl⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Dyad
