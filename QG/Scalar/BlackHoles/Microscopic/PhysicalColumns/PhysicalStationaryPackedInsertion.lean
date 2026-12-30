import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySlotIsometry
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbeddingAssembly

/-! The original stationary slot isometries assemble into a packed
insertion once their masked same-arm Gram is available. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion

open PhysicalStationaryOpening (Family)
open PhysicalStationarySlotRows (slotRows_orthogonal slotRows_fibre)
open PhysicalStationarySlotIsometry (slotHilbert read put put_wave slotRows_ordered coefficientSlot)
open PhysicalPolygonRead (Insertion)
open PhysicalPolygonOccupationScreen (Admitted hTag)
open PhysicalPolygonSlotGram (ColumnData column_inner)
open PhysicalPolygonRowClosure (rowMaskCLM)
open PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Integration (registeredStationaryCoefficient)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))
  (hw : Windows key.val G.bodies.C)

local notation "O" => A.table.atKey key
local notation "coef" => registeredStationaryCoefficient A key G

/-- Orthogonality of the original residual fibres after independent
physical charge cuts on different slots of a common arm. -/
def SameArmGram : Prop :=
  ∀ z z' : Slot, z ≠ z' → arm z = arm z' →
    ∀ (S T : Set Four) (hS : MeasurableSet S) (hT : MeasurableSet T) (u v : x.H.E),
      ⟪rowMaskCLM hS (coef z u), rowMaskCLM hT (coef z' v)⟫_ℂ = 0

private theorem data (z : Slot) (u : (slotHilbert A key G z).E) :
    ColumnData (Admitted (O).polygonChart c) z (read A key G z u) (put A key G hw z u) := by
  obtain ⟨_,hSet,_⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact ⟨put_wave A key G hw z u, slotRows_ordered A key G hw z u,
    slotRows_fibre A key G z u.2, hSet z,
    ((put A key G hw z).norm_map u).trans ((read A key G z).norm_map u).symm⟩

theorem put_inner (z z' : Slot) (u : (slotHilbert A key G z).E) (v : (slotHilbert A key G z').E) :
    ⟪put A key G hw z u, put A key G hw z' v⟫_ℂ = ⟪read A key G z u, read A key G z' v⟫_ℂ := by
  obtain ⟨hPole,_,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact column_inner (Admitted (O).polygonChart c)
    (fun odd n _ _ => hTag (O).polygonChart c odd n) hJ hPole
    (data A key G hw z u) (data A key G hw z' v)

private theorem put_orthogonal (hGram : SameArmGram A key G) :
    OrthogonalFamily ℂ (fun z : Slot => (slotHilbert A key G z).E) (put A key G hw) := by
  intro z z' h u v
  rw [put_inner]
  by_cases ha : arm z = arm z'
  · exact Submodule.inner_right_of_mem_orthogonal u.2 (slotRows_orthogonal A key G (hGram z z' h ha) v.2)
  · rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [slotRows_fibre A key G z u.2, slotRows_fibre A key G z' v.2] with q hU hV
    change (read A key G z u q ≠ 0 → _) at hU
    change (read A key G z' v q ≠ 0 → _) at hV
    by_cases hu : read A key G z u q = 0
    · simp [hu]
    · have hv : read A key G z' v q = 0 := by
        by_contra hv
        exact ha ((hU hu).1.symm.trans (hV hv).1)
      simp [hv]

/-- The packed isometry takes the strong orthogonal sum over the
original resident and departed slots of the stationary feed. -/
def insertion (hGram : SameArmGram A key G) : Insertion O where
  space := slotHilbert A key G
  put := (put_orthogonal A key G hw hGram).linearIsometry
  read := read A key G

theorem insertion_slot (hGram : SameArmGram A key G) (z : Slot) (u : (slotHilbert A key G z).E) :
    (insertion A key G hw hGram).slotInsertion z u = put A key G hw z u := by
  change (put_orthogonal A key G hw hGram).linearIsometry (lp.single 2 z u) = _
  exact (put_orthogonal A key G hw hGram).linearIsometry_apply_single u

/-- The original coefficients already belong to their exact packed
spaces. No separate slot range assumption is needed for this insertion. -/
theorem coefficient_mem_range (hGram : SameArmGram A key G) (z : Slot) (v : x.H.E) :
    coef z v ∈ range ((insertion A key G hw hGram).read z) :=
  ⟨coefficientSlot A key G z v, rfl⟩

end QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion
