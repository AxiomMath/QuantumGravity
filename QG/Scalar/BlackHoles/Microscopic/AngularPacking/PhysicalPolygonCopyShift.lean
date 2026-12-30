import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyGram
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLift
import QG.Scalar.BlackHoles.Binding.Vacancies.Shift

/-! Assemble the common physical successor of the selected polygon copies. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonCopyShift

open PhysicalPolygonCopyGram (Index placed_gram)
open PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Barriers.ApertureCoherentLift
  (closedSpan closedSpanIsometry column_total closedSpanIsometry_column)
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {price : Body.Calibration b}
  (S : PhysicalStationaryOpening.Family B) (G : ∀ q : Live B, Feed price (S.table.atKey q))
  (hw : ∀ q : Live B, Windows q.val (G q).bodies.C)

private abbrev Label (q : Live B) := Index S q (G q)

private def generator (k : ℕ) (q : Live B) (i : Label S G q) : x.H.E :=
  (PhysicalPolygonCopyColumns.complete S q (G q) (hw q) i.residual i.allowed k i.slot i.signs
    i.key i.reverse).choose

private theorem generator_placed (k : ℕ) (q : Live B) (i : Label S G q) :
    i.Placed k (generator S G hw k q i) :=
  (PhysicalPolygonCopyColumns.complete S q (G q) (hw q) i.residual i.allowed k i.slot i.signs
    i.key i.reverse).choose_spec

/-- The full closed span of the elementary signed tensor placements
at one selected key and one copy depth. -/
def space (k : ℕ) (q : Live B) : Submodule ℂ x.H.E := closedSpan (generator S G hw k q)

private instance space_complete (k : ℕ) (q : Live B) : CompleteSpace (space S G hw k q) := by
  unfold space
  infer_instance

def level (k : ℕ) (q : Live B) : Op x.H := (space S G hw k q).starProjection

theorem level_range (k : ℕ) (q : Live B) :
    (level S G hw k q).toLinearMap.range = space S G hw k q :=
  Submodule.range_starProjection _

private theorem cross_generator {k l : ℕ} {q q' : Live B} (hne : (k,q) ≠ (l,q'))
    (i : Label S G q) (j : Label S G q') :
    ⟪generator S G hw k q i, generator S G hw l q' j⟫_ℂ = 0 := by
  have hi := generator_placed S G hw k q i
  have hj := generator_placed S G hw l q' j
  by_cases hq : q = q'
  · subst q'
    have hkl : k ≠ l := fun he => hne (congrArg (fun n => (n, q)) he)
    let C := PhysicalPolygonCopyShapes.selected S q
    apply PhysicalAdmittedColours.placed_inner_eq_zero hi hj
    refine fun odd => ae_of_all _ fun a _ => ?_
    by_cases hi0 : i.wave k a.energy a.shape = 0
    · exact Or.inl hi0
    · refine Or.inr (not_ne_iff.mp fun hj0 => ?_)
      exact disjoint_left.mp (C.disjoint hkl)
        (C.support k i.slot i.signs i.key i.reverse _ _ hi0)
        (C.support l j.slot j.signs j.key j.reverse _ _ hj0)
  · exact PhysicalPolygonFocusSeparation.occupied_inner_eq_zero _ _
      (S.readsTT q) (S.readsTT q') (PhysicalAdmittedSignedGram.separated_of_keys S hq) hi.1 hj.1

private theorem level_apart :
    Pairwise (fun a b : ℕ × Live B => level S G hw a.1 a.2 * level S G hw b.1 b.2 = 0) := by
  rintro ⟨k,q⟩ ⟨l,q'⟩ hne
  ext v
  change level S G hw k q (level S G hw l q' v) = 0
  apply (Submodule.starProjection_apply_eq_zero_iff _).2
  apply (Submodule.mem_orthogonal _ _).2
  intro u hu
  have hv := Submodule.starProjection_apply_mem (space S G hw l q') v
  apply closure_span_pairing_left hu
  rintro _ ⟨i, rfl⟩
  apply inner_eq_zero_symm.mp
  apply closure_span_pairing_left hv
  rintro _ ⟨j, rfl⟩
  exact inner_eq_zero_symm.mp (cross_generator S G hw hne i j)

private theorem generator_gram (k : ℕ) (q : Live B) :
    Matrix.gram ℂ (generator S G hw k q) =
      Matrix.gram ℂ (QG.Scalar.Barriers.ApertureCoherentLift.column (generator S G hw (k + 1) q)) := by
  ext i j
  exact placed_gram (hw q) i j k (k + 1) (generator_placed S G hw k q i)
    (generator_placed S G hw k q j) (generator_placed S G hw (k + 1) q i)
    (generator_placed S G hw (k + 1) q j)

open QG.Scalar.Barriers.ApertureCoherentLift in
private def localSuccessor (k : ℕ) (q : Live B) :
    space S G hw k q ≃ₗᵢ[ℂ] space S G hw (k + 1) q := by
  let a := generator S G hw k q
  let b := generator S G hw (k + 1) q
  have h := generator_gram S G hw k q
  let U := closedSpanIsometry h
  apply LinearIsometryEquiv.ofSurjective U
  have hd := (QG.Recognition.totalSpan _).mp (column_total b)
  have hs : Submodule.span ℂ (range (column b)) ≤ U.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨column a i, closedSpanIsometry_column h i⟩
  intro v
  apply closure_minimal hs U.isometry.isClosedEmbedding.isClosed_range
  exact hd v

private def projectionCoordinates (k : ℕ) (q : Live B) :
    (level S G hw k q).toLinearMap.range ≃ₗᵢ[ℂ] space S G hw k q where
  toLinearEquiv := LinearEquiv.ofEq _ _ (level_range S G hw k q)
  norm_map' _ := rfl

/-- One countable physical successor acts on the admitted spans at every
selected key. The projection complement is fixed. -/
def levels : QG.Scalar.Binding.ShiftLevels x.H (Live B) where
  level := level S G hw
  projection := fun _ _ =>
    ⟨isSelfAdjoint_starProjection _, Submodule.isIdempotentElem_starProjection _⟩
  apart := level_apart S G hw
  successor := fun k q => (projectionCoordinates S G hw k q).trans
    ((localSuccessor S G hw k q).trans (projectionCoordinates S G hw (k + 1) q).symm)

private theorem shift_generator (k : ℕ) (q : Live B) (i : Label S G q) :
    (levels S G hw).shift (generator S G hw k q i) = generator S G hw (k + 1) q i := by
  let u := QG.Scalar.Barriers.ApertureCoherentLift.column (generator S G hw k q) i
  let v := (projectionCoordinates S G hw k q).symm u
  have hv : (v : x.H.E) = generator S G hw k q i := rfl
  rw [← hv, (levels S G hw).shift_successor k q v]
  change ((localSuccessor S G hw k q) ((projectionCoordinates S G hw k q) v) : x.H.E) = _
  rw [show (projectionCoordinates S G hw k q) v = u from LinearIsometryEquiv.apply_symm_apply _ _]
  exact congrArg Subtype.val (closedSpanIsometry_column (generator_gram S G hw k q) i)

/-- The common isometry shifts every admitted signed wave at fixed
residual, carrier energy, frame, momentum and scalar profile. -/
def copies (q : Live B) :
    let P := S.table.atKey q
    EmissionSpace.Copies price P.initial (G q).bodies.τ (G q).bodies.C P.d P.polygonShapes
      (levels S G hw).shift where
  shapes := (PhysicalPolygonCopyShapes.selected S q).shapes
  original := (PhysicalPolygonCopyShapes.selected S q).original
  colours := (PhysicalPolygonCopyShapes.selected S q).colours
  disjoint := (PhysicalPolygonCopyShapes.selected S q).disjoint
  support := (PhysicalPolygonCopyShapes.selected S q).support
  complete := PhysicalPolygonCopyColumns.complete S q (G q) (hw q)
  step V hV k z e j rev v hv := by
    let i : Label S G q := ⟨V, hV, z, e, j, rev⟩
    have he := placed_unique (PhysicalAdmittedSignedGram.orderedCoordinates_of_key S q)
      hv (generator_placed S G hw k q i)
    rw [he, shift_generator S G hw k q i]
    exact generator_placed S G hw (k + 1) q i

theorem admitted_apart : PhysicalAdmittedDepths.Apart (copies S G hw) :=
  PhysicalAdmittedSignedGram.admitted_apart S G (copies S G hw)

theorem admitted_transport : PhysicalAdmittedDepths.Transport (copies S G hw) :=
  PhysicalAdmittedSignedGram.admitted_transport S G (copies S G hw)

/-- To use the identical copies in an already registered shift, the
required comparison is agreement on these actual placed columns. -/
def RegisteredAgreement (IZ : Iso x.H x.H) : Prop :=
  ∀ k q (i : Index S q (G q)) v, i.Placed k v → IZ v = (levels S G hw).shift v

def copiesForRegistered {IZ : Iso x.H x.H} (h : RegisteredAgreement S G hw IZ) (q : Live B) :
    let P := S.table.atKey q
    EmissionSpace.Copies price P.initial (G q).bodies.τ (G q).bodies.C P.d P.polygonShapes IZ where
  shapes := (copies S G hw q).shapes
  original := (copies S G hw q).original
  colours := (copies S G hw q).colours
  disjoint := (copies S G hw q).disjoint
  support := (copies S G hw q).support
  complete := (copies S G hw q).complete
  step V hV k z e j rev v hv := by
    rw [h k q ⟨V, hV, z, e, j, rev⟩ v hv]
    exact (copies S G hw q).step V hV k z e j rev v hv

end QG.Scalar.Microscopic.PhysicalPolygonCopyShift
