import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeGraph
import QG.Registration.Span
import Mathlib.Analysis.Normed.Operator.Extend

/-! Equal ordinary commutant vector states identify the full relative
adjoint-read graphs by a complex-linear isometry on their read spaces. -/

noncomputable section

open Set Topology QG.ScalarModel QG.Recognition QG.Spectral QG.Registration
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {K : Hilbert}

private theorem commutant_mem_adjoint {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {T : Op K} (hT : T ∈ commutant M) :
    T.adjoint ∈ commutant M := by
  intro B hB
  change Commute (star T) B
  simpa only [star_star] using (hT (B.adjoint) (hM B hB)).star_left

private theorem generated_mem_adjoint {M : Algebra K} {T : Op K}
    (hT : T ∈ generated M) : T.adjoint ∈ generated M := by
  apply commutant_mem_adjoint _ hT
  intro C hC
  apply commutant_mem_adjoint _ hC
  rintro B (hB | ⟨B,hB,rfl⟩)
  · exact Or.inr ⟨B,hB,rfl⟩
  · exact Or.inl (by rwa [ContinuousLinearMap.adjoint_adjoint])

private abbrev adjointRead (M : Algebra K) (v : K.E) (T : commutant M) : K.E :=
  T.val.adjoint v

/-- The closed span of the ordinary commutant adjoint reads. -/
def relativeReadSpace (M : Algebra K) (v : K.E) : Submodule ℂ K.E :=
  (LinearMap.range (Finsupp.linearCombination ℂ (adjointRead M v))).topologicalClosure

/-- An ordinary commutant adjoint read in its closed span. -/
def relativeReadCol (M : Algebra K) (v : K.E) (T : commutant M) :
    relativeReadSpace M v :=
  ⟨adjointRead M v T, Submodule.le_topologicalClosure _ ⟨Finsupp.single T 1, by simp⟩⟩

private theorem equal_vectorState_adjointRead_gram {M : Algebra K} (hM : ∀ T ∈ M, T.adjoint ∈ M)
    {v w : K.E} (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) :
    Matrix.gram ℂ (adjointRead M v) = Matrix.gram ℂ (adjointRead M w) := by
  ext T B
  rw [Matrix.gram_apply, Matrix.gram_apply]
  change ⟪T.val.adjoint v,B.val.adjoint v⟫_ℂ = ⟪T.val.adjoint w,B.val.adjoint w⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact h (T.val * B.val.adjoint)
    (fun C hC => (T.property C hC).mul_left (commutant_mem_adjoint hM B.property C hC))

private theorem readInclusion_dense (V : Submodule ℂ K.E) :
    DenseRange (Submodule.inclusion V.le_topologicalClosure) := by
  apply (denseRange_inclusion_iff (s := (V : Set K.E)) V.le_topologicalClosure).mpr
  rw [Submodule.topologicalClosure_coe]

private theorem relativeReadSpace_iso {M : Algebra K}
    (hM : ∀ T ∈ M, T.adjoint ∈ M) {v w : K.E}
    (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) :
    ∃ U : relativeReadSpace M v ≃ₗᵢ[ℂ] relativeReadSpace M w,
      ∀ T, U (relativeReadCol M v T) = relativeReadCol M w T := by
  let x := adjointRead M v
  let y := adjointRead M w
  let X := (Finsupp.linearCombination ℂ x).range
  let Y := (Finsupp.linearCombination ℂ y).range
  let i := Submodule.inclusion X.le_topologicalClosure
  let j := Submodule.inclusion Y.le_topologicalClosure
  let e : X ≃ₗᵢ[ℂ] Y := spanEquiv (equal_vectorState_adjointRead_gram hM h)
  let _ : CompleteSpace K.E := K.complete
  let _ : CompleteSpace X.topologicalClosure := (Submodule.isClosed_topologicalClosure X).completeSpace_coe
  let _ : CompleteSpace Y.topologicalClosure := (Submodule.isClosed_topologicalClosure Y).completeSpace_coe
  have hn (u : X) : ‖j (e u)‖ = ‖i u‖ := e.norm_map u
  let U := e.toLinearEquiv.extendOfIsometry i j (readInclusion_dense X) (readInclusion_dense Y) hn
  refine ⟨U,fun T => ?_⟩
  let f : (commutant M) →₀ ℂ := Finsupp.single T 1
  have hix : i ((Finsupp.linearCombination ℂ x).rangeRestrict f) = relativeReadCol M v T := by
    apply Subtype.ext
    change Finsupp.linearCombination ℂ x f = x T
    simp [f]
  have hjy : j ((Finsupp.linearCombination ℂ y).rangeRestrict f) = relativeReadCol M w T := by
    apply Subtype.ext
    change Finsupp.linearCombination ℂ y f = y T
    simp [f]
  rw [← hix, ← hjy]
  change U (i ((Finsupp.linearCombination ℂ x).rangeRestrict f)) = _
  dsimp only [U]
  rw [LinearEquiv.extendOfIsometry_eq]
  congr 1
  exact spanEquiv_apply (equal_vectorState_adjointRead_gram hM h) f

private def readPairCol (M : Algebra K) (o v : K.E) (T : commutant M) :
    K.E × relativeReadSpace M v :=
  (T.val o,relativeReadCol M v T)

private def readPairIncl (M : Algebra K) (v : K.E) :
    K.E × relativeReadSpace M v → K.E × K.E :=
  Prod.map id Subtype.val

private theorem readPairIncl_closedEmbedding (M : Algebra K) (v : K.E) :
    IsClosedEmbedding (readPairIncl M v) :=
  (IsClosedEmbedding.id).prodMap
    (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal

private theorem relativePairGraph_eq_readPairIncl (M : Algebra K) (o v : K.E) :
    relativePairGraph M o v = readPairIncl M v '' closure (range (readPairCol M o v)) := by
  rw [← (readPairIncl_closedEmbedding M v).closure_image_eq, ← range_comp]
  unfold relativePairGraph
  congr 1
  ext p
  constructor
  · rintro ⟨T,hT,rfl⟩
    exact ⟨⟨T,hT⟩,rfl⟩
  · rintro ⟨T,rfl⟩
    exact ⟨T.val,T.property,rfl⟩

/-- Every closed relative read belongs to the closed span of the ordinary reads. -/
theorem relativePairGraph_snd_mem {M : Algebra K} {o v x a : K.E}
    (h : (x,a) ∈ relativePairGraph M o v) : a ∈ relativeReadSpace M v := by
  rw [relativePairGraph_eq_readPairIncl] at h
  obtain ⟨⟨y,b⟩,_,hb⟩ := h
  have hEq : (b : K.E) = a := congrArg Prod.snd hb
  exact hEq ▸ b.property

private theorem relativePairGraph_subtype_iff {M : Algebra K} {o v x : K.E}
    {a : relativeReadSpace M v} :
    (x,(a : K.E)) ∈ relativePairGraph M o v ↔ (x,a) ∈ closure (range (readPairCol M o v)) := by
  rw [relativePairGraph_eq_readPairIncl]
  change readPairIncl M v (x,a) ∈ readPairIncl M v '' _ ↔ _
  exact (readPairIncl_closedEmbedding M v).injective.mem_set_image

/-- Exact transport on the two closed adjoint-read ranges. The first
coordinate is fixed and the second is transported by the same isometry
that takes each unclosed commutant adjoint read to its replacement. -/
theorem relativePairGraph_isometric_transport {M : Algebra K} (hM : ∀ T ∈ M, T.adjoint ∈ M)
    (o v w : K.E) (h : ∀ T ∈ commutant M, ⟪v,T v⟫_ℂ = ⟪w,T w⟫_ℂ) :
    ∃ U : relativeReadSpace M v ≃ₗᵢ[ℂ] relativeReadSpace M w,
      (∀ T, U (relativeReadCol M v T) = relativeReadCol M w T) ∧
      ∀ x (a : relativeReadSpace M v),
        (x,(a : K.E)) ∈ relativePairGraph M o v ↔ (x,(U a : K.E)) ∈ relativePairGraph M o w := by
  obtain ⟨U,hU⟩ := relativeReadSpace_iso hM h
  refine ⟨U,hU,fun x a => ?_⟩
  let E := (Homeomorph.refl K.E).prodCongr U.toHomeomorph
  have hCols (T : commutant M) : E (readPairCol M o v T) = readPairCol M o w T := by
    exact Prod.ext rfl (hU T)
  have hImage : E '' range (readPairCol M o v) = range (readPairCol M o w) := by
    rw [← range_comp]
    exact congrArg range (funext hCols)
  rw [relativePairGraph_subtype_iff, relativePairGraph_subtype_iff]
  change (x,a) ∈ closure (range (readPairCol M o v)) ↔ E (x,a) ∈ closure (range (readPairCol M o w))
  rw [← hImage, ← E.image_closure]
  exact E.injective.mem_set_image.symm

end QG.Scalar.Laboratory.Enlargement
