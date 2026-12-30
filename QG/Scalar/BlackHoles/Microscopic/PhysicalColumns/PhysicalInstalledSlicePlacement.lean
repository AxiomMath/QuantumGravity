import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLiteralAdmission
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitCoefficientBudget
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPreplacementAction

/-! The original focused slot columns determine one contractive operator
on each released key, with image in the original zeroth copy. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live places)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalInstalledSlicePlacement

open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonSlotGram (SlotProfile)
open PhysicalPolygonOccupationScreen (Admitted)
open PhysicalOrderedSlotRealization (literalColumn literalColumns_sum_of_places)
open PhysicalFrozenChart (frozenInputProjection frozenInputProjection_project)
open OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient registeredStationaryPlaces_iff
  registeredStationaryPlaces_unique_norm registeredStationaryPlaces_exists_iff)

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (A : Family B) {b : Radius} {p : Body.Calibration b}
  (G : ∀ key : Live B, Feed p (A.table.atKey key))
  (K : ∀ key : Live B, PhysicalPolygonReadData (A.table.atKey key))

private abbrev Input (key : Live B) := frozenInputProjection reads key

/-- The range test is imposed only on the original released slice, and
includes its whole positive multiplicity. -/
def SlotRanges : Prop :=
  ∀ key u, Input reads key u = u → ∀ z : Slot,
    registeredStationaryCoefficient A key (G key) z u ∈ range ((K key).insertion.read z)

variable (hRange : SlotRanges reads A G K)

private theorem projected_fixed (key : Live B) (v : x.H.E) :
    Input reads key (Input reads key v) = Input reads key v :=
  DFunLike.congr_fun (frozenInputProjection_project reads key).isIdempotentElem.eq v

include hRange in
private theorem projected_places_exists (key : Live B) (v : x.H.E) :
    ∃ out, places (G key) (K key).read (Input reads key v) out :=
  (registeredStationaryPlaces_exists_iff A key (G key) (K key) _).mpr
    ⟨hRange key _ (projected_fixed reads key v),
      PhysicalOrderedFocusedRange.coefficient_summable A key (G key) _⟩

private def projectedColumn (key : Live B) (v : x.H.E) : x.H.E :=
  (projected_places_exists reads A G K hRange key v).choose

private theorem projectedColumn_places (key : Live B) (v : x.H.E) :
    places (G key) (K key).read (Input reads key v) (projectedColumn reads A G K hRange key v) :=
  (projected_places_exists reads A G K hRange key v).choose_spec

/-- The literal place equation supplies a bounded linear map on the actual
physical field by projecting to the original released slice. -/
def projectedPlacement (key : Live B) : Op x.H :=
  LinearMap.mkContinuous
    { toFun := projectedColumn reads A G K hRange key
      map_add' := fun u v => by
        let Y := projectedColumn reads A G K hRange key
        have hu := projectedColumn_places reads A G K hRange key u
        have hv := projectedColumn_places reads A G K hRange key v
        have hUV : places (G key) (K key).read (Input reads key (u + v)) (Y u + Y v) := by
          rw [registeredStationaryPlaces_iff] at hu hv ⊢
          exact ⟨by rw [map_add, hu.1, hv.1],
            fun z => by rw [map_add, hu.2 z, hv.2 z, map_add, map_add]⟩
        exact ((registeredStationaryPlaces_unique_norm A key (G key) (K key).read
          (projectedColumn_places reads A G K hRange key (u + v))).1 _ hUV).symm
      map_smul' := fun t u => by
        let Y := projectedColumn reads A G K hRange key
        have hu := projectedColumn_places reads A G K hRange key u
        have ht : places (G key) (K key).read (Input reads key (t • u)) (t • Y u) := by
          rw [registeredStationaryPlaces_iff] at hu ⊢
          exact ⟨by rw [map_smul, hu.1], fun z => by rw [map_smul, hu.2 z, map_smul, map_smul]⟩
        exact ((registeredStationaryPlaces_unique_norm A key (G key) (K key).read
          (projectedColumn_places reads A G K hRange key (t • u))).1 _ ht).symm }
    1 (fun u => by
      rw [one_mul]
      exact (PhysicalVisitCoefficientBudget.placed_norm_le A key (G key) (K key).read
        (projectedColumn_places reads A G K hRange key u)).trans
        (by simpa only [one_mul] using
          (Input reads key).le_of_opNorm_le (frozenInputProjection_project reads key).norm_le u))

theorem projectedPlacement_places (key : Live B) (v : x.H.E) :
    places (G key) (K key).read (Input reads key v) (projectedPlacement reads A G K hRange key v) :=
  projectedColumn_places reads A G K hRange key v

variable {IZ : Iso x.H x.H}
  (copies : ∀ key : Live B, EmissionSpace.Copies p (A.table.atKey key).initial
    (G key).bodies.τ (G key).bodies.C (A.table.atKey key).d (A.table.atKey key).polygonShapes IZ)
  (windows : ∀ key : Live B, Windows key.val (G key).bodies.C)
  (profiles : ∀ key z, SlotProfile (K key).insertion (Admitted (A.table.atKey key).polygonChart c) z)

/-- After the literal range and residual tests, the same contraction
places every input on the original spectral slice and lands in the
closed span of the original zeroth copy. -/
def slicePlacements (hAdmission : ∀ key v, Input reads key v = v → ∀ z : Slot,
    literalColumn A key (G key) v (windows key) z ∈ Submodule.span ℂ ((copies key).generators 0)) :
    PhysicalPreplacementAction.SlicePlacements reads copies (fun key => (K key).read) where
  put := projectedPlacement reads A G K hRange
  contract key v _ := by
    exact (PhysicalVisitCoefficientBudget.placed_norm_le A key (G key) (K key).read
      (projectedPlacement_places reads A G K hRange key v)).trans
      (by simpa only [one_mul] using
        (Input reads key).le_of_opNorm_le (frozenInputProjection_project reads key).norm_le v)
  read key v hv := by
    simpa only [Input, hv] using projectedPlacement_places reads A G K hRange key v
  admitted key v hv := by
    have h := projectedPlacement_places reads A G K hRange key v
    change places (G key) (K key).read (frozenInputProjection reads key v) _ at h
    rw [hv] at h
    have hs := literalColumns_sum_of_places A key (G key) v (windows key) (K key) (profiles key) h
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs
    apply Eventually.of_forall
    intro S
    change (∑ z ∈ S, literalColumn A key (G key) v (windows key) z) ∈
      PhysicalAdmittedDepths.space copies 0 key.val.1
    refine Submodule.sum_mem _ (fun z _ => ?_)
    apply Submodule.le_topologicalClosure
    apply Submodule.span_mono _ (hAdmission key v hv z)
    exact fun u hu => ⟨key, rfl, hu⟩

end QG.Scalar.Microscopic.PhysicalInstalledSlicePlacement
