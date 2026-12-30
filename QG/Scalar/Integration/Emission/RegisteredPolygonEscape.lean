import QG.Scalar.Integration.Emission.RegisteredPolygonCopies
import QG.Scalar.Scattering.Transport.FieldPolygonEscape
import QG.Scalar.Scattering.Transport.FieldPolygonFloor
import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Scalar.Scattering.Transport.FieldCutLocal

/-! The admitted projection of the registered polygon copies has a scalar cut action. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.PolygonCopies

open ScalarModel ScalarModel.BH Scattering
open Canonical.PolygonView (Row rows)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
variable {Y : AdmittedEnclosure E} {C₀ : ℝ} {N : ℕ}

/-- At each energy cut only finitely many keys contribute. At each key
the ordered coordinates give the cut test on the closed span of all copies. -/
theorem admitted (D : PolygonCopies Y C₀ N)
    (hProbability : ∀ q, IsProbabilityMeasure (D.μ q))
    (hPole : ∀ q odd j, AEMeasurable (fun a : Row => (D.chart q).pole a.shape j)
      ((rows (D.μ q) odd).restrict ((D.chart q).domain odd)))
    (hFinite : ∀ J : ℕ, Finite {q : D.Key // (D.s q).1 < J}) :
    FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => E.source.level a.1 (a.2, true))) := by
  classical
  let G (q : D.Key) := fieldPolygonGenerators (D.copies q)
  refine FieldCutAction.of_locallyFinite G ?_ ?_ ?_ ?_
  · intro q q' hqq' u hu v hv
    obtain ⟨d, hd⟩ := mem_iUnion.mp hu
    obtain ⟨e, he⟩ := mem_iUnion.mp hv
    by_cases h : d = e
    · subst e
      exact D.distinct d hqq' u hd v he
    have hz := E.source.apart
      (show (d, ((D.s q).1, true)) ≠ (e, ((D.s q').1, true)) from
        fun h' => h (congrArg Prod.fst h'))
    rw [← D.fixed q hd, ← D.fixed q' he, ← ContinuousLinearMap.adjoint_inner_right,
      (E.source.projection _ _).1.adjoint_eq]
    change ⟪u, (E.source.level d ((D.s q).1, true) *
      E.source.level e ((D.s q').1, true)) v⟫_ℂ = 0
    rw [hz, zero_apply, inner_zero_right]
  · intro l
    obtain ⟨J, hJ⟩ := fieldPolygon_floor x l
    have h : {q : D.Key | (D.s q).1 < J}.Finite := Set.finite_coe_iff.mp (hFinite J)
    refine ⟨h.toFinset, fun q hq u hu => ?_⟩
    have hFloor : J ≤ (D.s q).1 := le_of_not_gt (fun he => hq (h.mem_toFinset.mpr he))
    exact hJ (D.s q) hFloor _ _ (D.chart q) u
      (fieldPolygonOccupied (D.copies q) (subset_closure (Submodule.subset_span hu)))
  · intro q v hv hu
    let : IsProbabilityMeasure (D.μ q) := hProbability q
    exact FieldCutSequence.of_polygon (D.copies q) (D.ordered q).jacobianMeasurable
      (hPole q) hv hu
  · intro v
    let R (a : ℕ × ℕ) := E.source.level a.1 (a.2, true)
    let K := (Submodule.span ℂ (⋃ q, G q)).topologicalClosure
    have h : (⨆ a, (R a).range) ≤ K := by
      refine iSup_le fun a u hu => ?_
      have he : R a u = u := by
        obtain ⟨w, rfl⟩ := hu
        exact DFunLike.congr_fun (E.source.projection a.1 (a.2, true)).2 w
      have hmem := (Y.enclosure a.1 a.2 u).mp he
      rw [D.generators] at hmem
      refine closure_mono (Submodule.span_mono ?_) hmem
      rintro y ⟨q, _, hq⟩
      exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨a.1, hq⟩⟩
    exact closure_minimal h (Submodule.isClosed_topologicalClosure _)
      ((⨆ a, (R a).range).topologicalClosure.starProjection_apply_mem v)

end QG.Scalar.Integration.RegisteredEmission.PolygonCopies
