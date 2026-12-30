import QG.Scalar.BlackHoles.Records.Memory.Alignment
import Mathlib.Analysis.Normed.Operator.Extend

/-! Unitary extension on a common closed span, fixing its orthogonal complement. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel Registration

variable {H : Hilbert} {ι : Type*}

private def extendClosedSubspace (K : Submodule ℂ H.E) [K.HasOrthogonalProjection]
    (U : K ≃ₗᵢ[ℂ] K) : Unitary H H := by
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let V : H.E ≃ₗ[ℂ] H.E :=
    (e.symm.trans (U.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ Kᗮ))).trans e
  refine { toLinearEquiv := V, norm_map' := ?_ }
  intro v
  obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
  have hV : V (e (p, q)) = (U p : H.E) + (q : H.E) := by
    change e ((U.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ Kᗮ)) (e.symm (e (p,q)))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [hV, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖(U p : H.E) + (q : H.E)‖ ^ 2 = ‖(p : H.E) + (q : H.E)‖ ^ 2
  simp only [_root_.sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _
      _ (Submodule.inner_right_of_mem_orthogonal (U p).property q.property),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _
      _ (Submodule.inner_right_of_mem_orthogonal p.property q.property)]
  change ‖U p‖ * ‖U p‖ + ‖(q : H.E)‖ * ‖(q : H.E)‖ =
    ‖p‖ * ‖p‖ + ‖(q : H.E)‖ * ‖(q : H.E)‖
  rw [U.norm_map]

private theorem extendClosedSubspace_apply (K : Submodule ℂ H.E) [K.HasOrthogonalProjection]
    (U : K ≃ₗᵢ[ℂ] K) (p : K) : extendClosedSubspace K U p = (U p : H.E) := by
  simp [extendClosedSubspace]

private theorem extendClosedSubspace_apply_orthogonal
    (K : Submodule ℂ H.E) [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[ℂ] K) (q : Kᗮ) :
    extendClosedSubspace K U q = (q : H.E) := by
  simp [extendClosedSubspace]

private theorem inclusion_dense (S : Submodule ℂ H.E) :
    DenseRange (Submodule.inclusion S.le_topologicalClosure) := by
  apply (denseRange_inclusion_iff (s := (S : Set H.E)) S.le_topologicalClosure).mpr
  rw [Submodule.topologicalClosure_coe]

/-- Give the exact physical gate from equal Gram kernels and equality of
the two closed spans. The gate fixes all untouched vectors and is valid
for infinite families of spectator columns. -/
theorem unitary_of_common_closed_span (x y : ι → H.E)
    (hxy : Matrix.gram ℂ x = Matrix.gram ℂ y)
    (hspan : (Submodule.span ℂ (range x)).topologicalClosure =
      (Submodule.span ℂ (range y)).topologicalClosure) :
    ∃ U : Unitary H H, (∀ i, U (x i) = y i) ∧
      ∀ v, (∀ i, ⟪x i,v⟫_ℂ = 0) → U v = v := by
  let X := LinearMap.range (Finsupp.linearCombination ℂ x)
  let Y := LinearMap.range (Finsupp.linearCombination ℂ y)
  let K := X.topologicalClosure
  have hY : Y.topologicalClosure = K := by
    simpa [X, Y, K, Finsupp.range_linearCombination] using hspan.symm
  let ein := Submodule.inclusion X.le_topologicalClosure
  let eout := Submodule.inclusion (show Y ≤ K from hY ▸ Y.le_topologicalClosure)
  have hn (v : X) : ‖eout (spanEquiv hxy v)‖ = ‖ein v‖ := (spanEquiv hxy).norm_map v
  have he : DenseRange eout := by
    apply (denseRange_inclusion_iff (s := (Y : Set H.E))
      (show (Y : Set H.E) ⊆ K from hY ▸ Y.le_topologicalClosure)).mpr
    rw [← hY, Submodule.topologicalClosure_coe]
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure X).completeSpace_coe
  let V := (spanEquiv hxy).toLinearEquiv.extendOfIsometry ein eout (inclusion_dense X) he hn
  refine ⟨extendClosedSubspace K V, ?_, ?_⟩
  · intro i
    let a := (Finsupp.linearCombination ℂ x).rangeRestrict (Finsupp.single i 1)
    have ha : ((ein a : K) : H.E) = x i := by simp [ein, a]
    rw [← ha, extendClosedSubspace_apply]
    change ((V (ein a) : K) : H.E) = _
    rw [LinearEquiv.extendOfIsometry_eq]
    change (spanEquiv hxy a : H.E) = _
    rw [show a = (Finsupp.linearCombination ℂ x).rangeRestrict (Finsupp.single i 1) from rfl,
      spanEquiv_apply]
    simp
  · intro v hv
    have hm : v ∈ Kᗮ := by
      change v ∈ X.topologicalClosureᗮ
      rw [Submodule.orthogonal_closure, show X = Submodule.span ℂ (range x)
        from Finsupp.range_linearCombination _]
      exact (Submodule.mem_orthogonal _ _).mpr (fun w hw => Submodule.span_induction
        (fun w ⟨i, e⟩ => e ▸ hv i) (inner_zero_left _)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hw)
    exact extendClosedSubspace_apply_orthogonal K V ⟨v, hm⟩

end QG.Scalar.Records
