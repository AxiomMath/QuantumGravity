import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeAtlas
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDemand
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalSignedShapeGrid
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCarrier

/-! The exact chart, retained radial packing and signed shapes from one
finite allocation of the original labels on a live dyad. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.PolygonView
open QG.ScalarModel.BH.IdleLaw (Shape41 Packed reserve)

namespace QG.Scalar.Microscopic.PhysicalQuantitativeShapes

open PhysicalShapeDemand (LiveKey Date Label BinLabel dateValue)
open PhysicalShapeGrid (Grid)
open PhysicalPolygonArmPatches (Allocation Index)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {j copies : ℕ}
  {U V : Set Shape41} {ρ : ℝ}
  {h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val}
  {K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val}
  (G : Grid U ρ (Label copies h K))

/-- The original coefficients determine the setting, parity, arm and
last date of their open chart region. The mirror label uses the same
positive region before reflection. -/
def regionOf : Label copies h K → Index (Fin copies × LiveKey B j)
  | ⟨q, e, ⟨l, .inl (a, _)⟩⟩ => ((q, l), .live a, e.2)
  | ⟨q, e, ⟨l, .inr (a, t)⟩⟩ => ((q, l), .spent a (dateValue t), e.2)

variable (T : Allocation (Fin copies × LiveKey B j) V)
  (hU : U ⊆ PhysicalPolygonPoles.positivePatch) (hV : V ⊆ PhysicalPolygonPoles.positivePatch)
  (hUV : Disjoint U V)

/-- Both the finite retained cells and the countable reserve belong to
the same signed chart. -/
def allocation : Allocation (Fin copies × LiveKey B j) PhysicalPolygonPoles.positivePatch :=
  PhysicalShapeAtlas.allocate G regionOf T hU hV hUV
    (fun _ hy => PhysicalPolygonPoles.positivePatch_axis_pos hy)

private def liveIndex (q : Fin copies) (l : LiveKey B j) (a : Fin 2) (odd : Bool) :
    BinLabel (h l) (K l) ↪ Label copies h K where
  toFun d := (q, (false, odd), ⟨l, .inl (a, d)⟩)
  inj' := by
    intro b d hd
    simpa using hd

private def spentIndex (q : Fin copies) (l : LiveKey B j) (a : Fin 3) (odd : Bool) (t : Date j) :
    Unit ↪ Label copies h K where
  toFun _ := (q, (false, odd), ⟨l, .inr (a, t)⟩)
  inj' _ _ _ := Subsingleton.elim _ _

/-- The exact restricted radial indices in one live arm have disjoint
closed inner supports in that arm's chart region. -/
def liveGrid (q : Fin copies) (l : LiveKey B j) (a : Fin 2) (odd : Bool) :
    Grid ((allocation G T hU hV hUV).live (q, l) a odd) (ρ / 2) (BinLabel (h l) (K l)) :=
  PhysicalShapeAtlas.innerGrid G regionOf T hU hV hUV _ (liveIndex q l a odd) (fun _ => rfl)

/-- The claimed last date has one inner cell in its exact spent arm. -/
def spentGrid (q : Fin copies) (l : LiveKey B j) (a : Fin 3) (odd : Bool) (t : Date j) :
    Grid ((allocation G T hU hV hUV).spent (q, l) a odd (dateValue t)) (ρ / 2) Unit :=
  PhysicalShapeAtlas.innerGrid G regionOf T hU hV hUV _ (spentIndex q l a odd t) (fun _ => rfl)

private theorem radius_lt (hρ : ρ / 2 < r j ^ (-1 / 2 : ℝ)) (l : LiveKey B j) :
    ρ / 2 < r l.val.val.1 ^ (-1 / 2 : ℝ) := by
  rw [l.property]
  exact hρ

variable (hρ : ρ / 2 < r j ^ (-1 / 2 : ℝ))

/-- The canonical `Packed` uses the retained spectral basis and the
actual finite grid of its zero live axis and even character. -/
def packed (q : Fin copies) (l : LiveKey B j) : Packed l.val.val := by
  let D := K l
  let base := liveGrid G T hU hV hUV q l 0 false
  exact PackedRadialBins.toPacked (h l) packingTaper packingTaper_window
    (fun i => D.vector i) (fun i => Lp.memLp (D.vector i))
    (fun i => ⟨D.eigenvalue i, (D.interval i).1, D.cutoff i⟩) D.unit D.full
    (fun b d => (base.digit ⟨b, d⟩).wave) (base.boxes (radius_lt hρ l))

variable [Countable (LiveKey B j)] {μ : Measure Mat3} (hμ : uniformFrames μ)
  (q : Fin copies) (l : LiveKey B j) (hw : PhysicalPolygonRows.Windows l.val.val)

local notation "P" => allocation G T hU hV hUV

/-- The actual physical chart for this copy of the setting. -/
def chart : Chart l.val.val μ PhysicalPolygonMirror.shape :=
  PhysicalPolygonCarrier.chart P (q, l) hw hμ

private def patches :
    PackedShapeDigits.PhysicalPatches (chart G T hU hV hUV hμ q l hw)
      (packed G T hU hV hUV hρ q l) := by
  apply (P).physicalPatches (q, l) _ _ rfl rfl rfl rfl rfl _
    (PhysicalPolygonDyadColours.packed_pulse_subset _)
  intro y hy ζ hζ
  exact PhysicalPolygonChart.chart_hasCoordinates P (q, l) hw μ PhysicalPolygonCentredMeasure.density
    (fun _ hy => PhysicalPolygonCentredMeasure.density_pos
      (((P).positive_subset (q, l)).trans PhysicalPolygonPoles.positivePatch_subset) hy)
    (PhysicalPolygonCarrier.measureIdentity P (q, l) hw hμ) (Or.inl hy) hζ

omit [Countable (LiveKey B j)] in
private theorem mirror_eq_neg_of_region {i : Index (Fin copies × LiveKey B j)} {y : Shape41}
    (hy : y ∈ (P).region i) : PhysicalPolygonMirror.mirror y = -y :=
  PhysicalPolygonMirror.mirror_eq_neg ((P).base_positive y ((P).region_subset i hy)).ne'

/-- The live signed shapes use the finite inner cells for exactly the
retained radial rank at each original bin. -/
def livePackets (a : Fin 2) (odd : Bool) :
    PackedShapeDigits.SignedPackets (chart G T hU hV hUV hμ q l hw)
      (BinLabel (h l) (K l)) ((P).live (q, l) a odd) :=
  (liveGrid G T hU hV hUV q l a odd).signedPackets _ (fun _ hy => Or.inl ((P).live_subset_positive _ _ _ hy))
    (fun _ hy => mirror_eq_neg_of_region G T hU hV hUV hy) (radius_lt hρ l)

/-- This is the choice of signed packets used on each finite spent date,
including the last-date default. -/
def finiteSpentPackets (a : Fin 3) (odd : Bool) (t : Date j) :
    PackedShapeDigits.SignedPackets (chart G T hU hV hUV hμ q l hw)
      Unit ((P).spent (q, l) a odd (dateValue t)) :=
  (spentGrid G T hU hV hUV q l a odd t).signedPackets _
    (fun _ hy => Or.inl ((P).spent_subset_positive _ _ _ _ hy))
    (fun _ hy => mirror_eq_neg_of_region G T hU hV hUV hy) (radius_lt hρ l)

private theorem dateValue_injective : Function.Injective (@dateValue j) := by
  intro a b hdate
  cases a <;> cases b <;> simp_all [dateValue, Fin.ext_iff]

private theorem transportDate {φ : Option ℕ → Sort*} (g : ∀ d : Date j, φ (dateValue d))
    {a b : Date j} (e : dateValue a = dateValue b) : (e ▸ g a) = g b := by
  have he := dateValue_injective e
  subst b
  rfl

/-- Preserve the original `Option ℕ` family of spent dates. Those in
the finite range come from the grid, and all other dates have their
individual open reserve regions. -/
def spentPackets (a : Fin 3) (odd : Bool) (t : Option ℕ) :
    PackedShapeDigits.SignedPackets (chart G T hU hV hUV hμ q l hw)
      Unit ((P).spent (q, l) a odd t) :=
  if ht : ∃ b : Date j, dateValue b = t then
    ht.choose_spec ▸ finiteSpentPackets G T hU hV hUV hρ hμ q l hw a odd ht.choose
  else
    Classical.choice <| PackedShapeDigits.exists_signedPackets _ Unit
      ((P).region_open _) ((P).region_nonempty _)
      (fun _ hy => Or.inl ((P).spent_subset_positive _ _ _ _ hy))

theorem spentPackets_finite (a : Fin 3) (odd : Bool) (b : Date j) :
    spentPackets G T hU hV hUV hρ hμ q l hw a odd (dateValue b) =
      finiteSpentPackets G T hU hV hUV hρ hμ q l hw a odd b := by
  have hb : ∃ d : Date j, dateValue d = dateValue b := ⟨b, rfl⟩
  unfold spentPackets
  rw [dite_eq_left hb]
  exact transportDate (φ := fun t => PackedShapeDigits.SignedPackets
    (chart G T hU hV hUV hμ q l hw) Unit ((P).spent (q, l) a odd t)) (fun d => finiteSpentPackets G T hU hV hUV hρ hμ q l hw a odd d)
    hb.choose_spec

/-- Both actual shape assignments of the canonical packed clock. -/
def shapes : Shapes (chart G T hU hV hUV hμ q l hw) (packed G T hU hV hUV hρ q l) :=
  PackedShapeDigits.shapesOfPackets _ (patches G T hU hV hUV hρ hμ q l hw)
    (livePackets G T hU hV hUV hρ hμ q l hw)
    (spentPackets G T hU hV hUV hρ hμ q l hw)

end QG.Scalar.Microscopic.PhysicalQuantitativeShapes
