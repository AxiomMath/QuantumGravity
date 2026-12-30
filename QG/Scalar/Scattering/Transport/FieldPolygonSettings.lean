import QG.Scalar.Scattering.Transport.FieldPolygonEscape
import QG.Scalar.Scattering.Transport.FieldPolygonFloor
import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Scalar.Scattering.Transport.FieldCutLocal
import QG.Canonical.BlackHoles.ClockChart

/-! Combine all live keys at all copy depths on the original clock.
Only finitely many live keys can contribute at a fixed free-energy cut. -/

noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BH.IdleLaw
open Canonical.PolygonView (Row rows)
open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    {T : Table B} {D : Placement M T} {L : Chart D} (N : Link D L)

/-- The two measurability inputs of the physical polygon calculation. -/
def FieldPolygonRegular (T : Table B) : Prop :=
  ∀ s : Live B, let A := (T.atKey s).polygonChart
    (∀ odd, AEMeasurable (jacobianWeight A)
      ((rows (T.atKey s).frame.μ odd).restrict (A.domain odd))) ∧
    ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows (T.atKey s).frame.μ odd).restrict (A.domain odd))

private theorem fieldPolygon_level {s : Live B} {u : x.H.E} {d : ℕ}
    (hu : u ∈ (N.copies s).generators d) :
    D.shifts.source.level d (s.val.1,true) u = u :=
  (N.enclosure d s.val.1 u).mpr
    (subset_closure (Submodule.subset_span ⟨s,rfl,hu⟩))

private theorem fieldPolygon_apart : Pairwise fun s t : Live B =>
    ∀ u ∈ fieldPolygonGenerators (N.copies s), ∀ v ∈ fieldPolygonGenerators (N.copies t),
      ⟪u,v⟫_ℂ = 0 := by
  intro s t hst u hu v hv
  obtain ⟨d,hd⟩ := mem_iUnion.mp hu
  obtain ⟨e,he⟩ := mem_iUnion.mp hv
  by_cases h : d = e
  · subst e
    exact N.distinct d hst u hd v he
  have hd' := fieldPolygon_level N hd
  have he' := fieldPolygon_level N he
  have hz := D.shifts.source.apart
    (show (d,(s.val.1,true)) ≠ (e,(t.val.1,true)) from fun h' => h (congrArg Prod.fst h'))
  rw [← hd', ← he', ← ContinuousLinearMap.adjoint_inner_right,
    (D.shifts.source.projection _ _).1.adjoint_eq]
  change ⟪u,(D.shifts.source.level d (s.val.1,true) *
    D.shifts.source.level e (t.val.1,true)) v⟫_ℂ = 0
  rw [hz, zero_apply, inner_zero_right]

private theorem fieldPolygonEnclosed (v : x.H.E) :
    fieldCutLevelSum (fun a : ℕ × ℕ => D.shifts.source.level a.1 (a.2,true)) v ∈
      closure (Submodule.span ℂ (⋃ s, fieldPolygonGenerators (N.copies s)) : Set x.H.E) := by
  let R := fun a : ℕ × ℕ => D.shifts.source.level a.1 (a.2,true)
  let K := (Submodule.span ℂ (⋃ s, fieldPolygonGenerators (N.copies s))).topologicalClosure
  have h : (⨆ a, (R a).range) ≤ K := by
    refine iSup_le fun a u hu => ?_
    have he : R a u = u := by
      obtain ⟨w,rfl⟩ := hu
      exact DFunLike.congr_fun (D.shifts.source.projection a.1 (a.2,true)).2 w
    have hmem := (N.enclosure a.1 a.2 u).mp he
    refine closure_mono (Submodule.span_mono ?_) hmem
    rintro y ⟨s,_,hs⟩
    exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨a.1,hs⟩⟩
  exact closure_minimal h (Submodule.isClosed_topologicalClosure _)
    ((⨆ a, (R a).range).topologicalClosure.starProjection_apply_mem v)

include N in
theorem FieldCutAction.admitted (hT : FieldPolygonRegular T)
    (hfinite : ∀ J : ℕ, Finite {s : Live B // s.val.1 < J}) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.shifts.source.level a.1 (a.2,true))) := by
  classical
  refine FieldCutAction.of_locallyFinite (fun s => fieldPolygonGenerators (N.copies s))
    (fieldPolygon_apart N) ?_ ?_ (fieldPolygonEnclosed N)
  · intro l
    obtain ⟨J,hJ⟩ := fieldPolygon_floor x l
    have h : {s : Live B | s.val.1 < J}.Finite := Set.finite_coe_iff.mp (hfinite J)
    refine ⟨h.toFinset, fun s hs u hu => ?_⟩
    have hfloor : J ≤ s.val.1 := le_of_not_gt (fun he => hs (h.mem_toFinset.mpr he))
    exact hJ s.val hfloor _ _ (T.atKey s).polygonChart u
      (fieldPolygonOccupied (N.copies s) (subset_closure (Submodule.subset_span hu)))
  · intro s v hv hu
    let : IsProbabilityMeasure (T.atKey s).frame.μ := (T.atKey s).frame.uniform.1
    exact FieldCutSequence.of_polygon (N.copies s) (hT s).1 (hT s).2 hv hu

end QG.Scalar.Scattering
