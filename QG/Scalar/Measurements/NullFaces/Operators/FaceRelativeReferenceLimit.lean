import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeLimit
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateReferenceCompression

/-! Lower semicontinuity for the common finite reference erasure channels. -/

noncomputable section
open Filter
open scoped Classical Topology ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.ReferenceCompression

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records
open QG.Scalar.Laboratory.RelativeVariational

variable {A K R E E' T : Hilbert}

private theorem rightInclusion (J : Split A R E) (D : Split A K T) (U : Iso K R) :
    ∃ V : Iso T E, ∀ a k, V (D.pair a k) = J.pair a (U k) := by
  let src (p : A.E × K.E) := D.pair p.1 p.2
  let dst (p : A.E × K.E) := J.pair p.1 (U p.2)
  have hg : Matrix.gram ℂ dst = Matrix.gram ℂ src := by
    ext p q
    simp only [Matrix.gram_apply, src, dst, J.inner, D.inner, U.inner_map_map]
  let f := Finsupp.linearCombination ℂ dst
  let V := f.extendOfIsometry (pairTotal D) (QG.Registration.combination_norm hg)
  refine ⟨V, fun a k => ?_⟩
  simpa only [f, Finsupp.linearCombination_single, one_smul] using
    LinearMap.extendOfIsometry_eq f (pairTotal D) (QG.Registration.combination_norm hg)
      (Finsupp.single (a,k) 1)

private theorem rightInclusion_adjoint (J : Split A R E) (D : Split A K T) (U : Iso K R)
    (V : Iso T E) (hV : ∀ a k, V (D.pair a k) = J.pair a (U k)) (a : A.E) (z : R.E) :
    V.toContinuousLinearMap.adjoint (J.pair a z) = D.pair a (U.toContinuousLinearMap.adjoint z) := by
  apply eqByTotal (pairTotal D)
  rintro ⟨u, v⟩
  change ⟪D.pair u v, V.toContinuousLinearMap.adjoint (J.pair a z)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪V (D.pair u v), J.pair a z⟫_ℂ = _
  rw [hV, J.inner, D.inner, ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem rightInclusion_sandwich (J : Split A R E) (D : Split A K T) (U : Iso K R)
    (V : Iso T E) (hV : ∀ a k, V (D.pair a k) = J.pair a (U k)) (B : Op A) (C : Op K) :
    sandwich V.toContinuousLinearMap.adjoint (D.left.pull B * D.right.pull C) =
      J.left.pull B * J.right.pull (sandwich U.toContinuousLinearMap.adjoint C) := by
  apply onTotal (pairTotal J)
  rintro ⟨a,z⟩
  change V.toContinuousLinearMap.adjoint.adjoint
    ((D.left.pull B * D.right.pull C) (V.toContinuousLinearMap.adjoint (J.pair a z))) = _
  rw [ContinuousLinearMap.adjoint_adjoint, rightInclusion_adjoint J D U V hV,
    mul_apply_eq_comp, D.second, D.first]
  change V (D.pair (B a) (C (U.toContinuousLinearMap.adjoint z))) = _
  rw [hV, mul_apply_eq_comp, J.second, J.first]
  change J.pair (B a) (U (C (U.toContinuousLinearMap.adjoint z))) =
    J.pair (B a) (U.toContinuousLinearMap.adjoint.adjoint (C (U.toContinuousLinearMap.adjoint z)))
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

private theorem sandwich_comp {H₁ H₂ H₃ : Hilbert} (V : Between H₁ H₂) (U : Between H₂ H₃)
    (B : Op H₃) : sandwich V (sandwich U B) = sandwich (U.comp V) B := by
  apply operatorDiag
  intro u
  simp only [sandwichEntry, ContinuousLinearMap.comp_apply]

private def headInclusion (S : Submodule ℂ R.E) [FiniteDimensional ℂ S] :
    Iso (.mk S) R where
  toLinearMap := S.subtype
  norm_map' _ := rfl

private theorem erase_sandwich {ι : Type} (S : Submodule ℂ R.E) [FiniteDimensional ℂ S]
    (b : HilbertBasis ι ℂ R.E) (B : Op (.mk S)) :
    (erase S b).pull (sandwich (keepIso S).toContinuousLinearMap.adjoint B) =
      sandwich (headInclusion S).toContinuousLinearMap.adjoint B := by
  have hz : (keepIso S).toContinuousLinearMap.adjoint (flagVector S) = 0 := by
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, ← inner_conj_symm]
    change (starRingEnd ℂ) ⟪flagVector S, keepIso S x⟫_ℂ = 0
    rw [flag_orthogonal, map_zero]
  rw [erase_pull, sandwich_comp]
  have he : (keepIso S).toContinuousLinearMap.adjoint.comp
      ((keepIso S).toContinuousLinearMap.comp S.orthogonalProjectionOnto) =
      (headInclusion S).toContinuousLinearMap.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    change (keepIso S).toContinuousLinearMap.adjoint ((keepIso S) (S.orthogonalProjectionOnto x)) = _
    exact (adjointIso (H := .mk S) (K := flaggedSpace S) (keepIso S)
      (S.orthogonalProjectionOnto x)).trans
      (DFunLike.congr_fun (Submodule.adjoint_subtypeL S) x).symm
  change sandwich ((keepIso S).toContinuousLinearMap.adjoint.comp
      ((keepIso S).toContinuousLinearMap.comp S.orthogonalProjectionOnto)) B + _ = _
  rw [he]
  have hf : ev (flagVector S) (sandwich (keepIso S).toContinuousLinearMap.adjoint B) = 0 := by
    rw [ev, sandwichEntry, hz, inner_zero_left]
  rw [hf, zero_smul, add_zero]

private theorem exists_referenceReturn {ι : Type} (b : HilbertBasis ι ℂ R.E) (s : Finset ι)
    (J : Split A R E) (J' : Split A (flaggedSpace (referenceHead b s)) E') :
    ∃ V : Operation E' E, ∀ B : Op E,
      (compress J J' (headChannel b s)).pull (V.pull B) =
        sandwich (J.right.pull (truncate b s)) B := by
  let S := referenceHead b s
  let U := headInclusion S
  let W : Iso (.mk S) (flaggedSpace S) := keepIso S
  obtain ⟨T, ⟨D⟩⟩ := hasSplit A (.mk S)
  obtain ⟨M, hM⟩ := rightInclusion J D U
  obtain ⟨N, hN⟩ := rightInclusion J' D W
  let F : Between E' E := M.toContinuousLinearMap.comp N.toContinuousLinearMap.adjoint
  have hF (z : E'.E) : ‖F z‖ ^ 2 + ‖(0 : Between E' E) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖M (N.toContinuousLinearMap.adjoint z)‖ ≤ _
    rw [M.norm_map]
    have hn : ‖N.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact N.norm_toContinuousLinearMap_le
    simpa only [one_mul] using N.toContinuousLinearMap.adjoint.le_of_opNorm_le hn z
  refine ⟨twoBranch F 0 hF, fun B => ?_⟩
  have hpull (C : Op T) :
      (compress J J' (headChannel b s)).pull (sandwich N.toContinuousLinearMap.adjoint C) =
        sandwich M.toContinuousLinearMap.adjoint C := by
    refine finite_test_ext D ((compress J J' (headChannel b s)).pull.comp
      (sandwich N.toContinuousLinearMap.adjoint)) (sandwich M.toContinuousLinearMap.adjoint) ?_ C
    intro X Y
    rw [ContinuousLinearMap.comp_apply, rightInclusion_sandwich J' D W N hN,
      rightInclusion_sandwich J D U M hM, compress_product]
    unfold headChannel
    rw [erase_sandwich]
  change (compress J J' (headChannel b s)).pull ((sandwich F + sandwich (0 : Between E' E)) B) = _
  rw [add_apply, sandwichZero, add_zero, ← sandwich_comp, hpull, sandwich_comp]
  apply congrArg (fun V : Op E => sandwich V B)
  apply onTotal (pairTotal J)
  rintro ⟨a,z⟩
  change M (M.toContinuousLinearMap.adjoint (J.pair a z)) = _
  rw [rightInclusion_adjoint J D U M hM, hM, J.second, ← referenceHead_projection]
  change J.pair a (U (S.subtypeL.adjoint z)) = J.pair a (S.starProjection z)
  rw [Submodule.adjoint_subtypeL]
  rfl

/-- The canonical relative entropy on the full register and reference is at most
the lower limit of the relative entropies of the same two states after common
reference compression. Each compression retains the same register. -/
theorem relative_le_liminf_headChannel {ι : Type} [Countable ι] [FiniteDimensional ℂ A.E]
    (b : HilbertBasis ι ℂ R.E) (J : Split A R E) (E' : Finset ι → Hilbert)
    (J' : ∀ s, Split A (flaggedSpace (referenceHead b s)) (E' s)) (ρ σ : State E) :
    relative ρ σ ≤ Filter.liminf (fun s : Finset ι =>
      relative (pushed (compress J (J' s) (headChannel b s)) ρ)
        (pushed (compress J (J' s) (headChannel b s)) σ)) atTop := by
  let _ : (atTop : Filter (Finset ι)).IsCountablyGenerated := inferInstance
  let _ : ∀ s, FiniteDimensional ℂ (E' s).E := fun s =>
    (productBasis (J' s) (stdOrthonormalBasis ℂ A.E)
      (stdOrthonormalBasis ℂ (flaggedSpace (referenceHead b s)).E)).toBasis.finiteDimensional_of_finite
  choose V hV using fun s => exists_referenceReturn b s J (J' s)
  have hread (τ : State E) (B : Op E) (i : Finset ι) :
      (pushed (compress J (J' i) (headChannel b i)) τ).read ((V i).pull B) =
        τ.read (sandwich (J.right.pull (truncate b i)) B) :=
    (pushed_reduced _ τ _).trans (congrArg (fun C => τ.read C) (hV i B))
  refine relative_le_liminf_of_returned_reads atTop E' ρ σ _ _ V ?_ ?_
  · intro B
    simpa only [hread] using joint_head_reads b J ρ B
  · intro B
    simpa only [hread] using joint_head_reads b J σ B

/-- A uniform bound for the compressed output information also bounds the
original information, using the pushed product of the original marginals. -/
theorem quantumInfo_le_of_finite_heads {ι : Type} [Countable ι] [FiniteDimensional ℂ A.E]
    (b : HilbertBasis ι ℂ R.E) (J : Split A R E) (E' : Finset ι → Hilbert)
    (J' : ∀ s, Split A (flaggedSpace (referenceHead b s)) (E' s))
    {ρ : State E} {I C : ℝ≥0∞} (hI : Comm.quantumInfo J ρ I)
    (hbound : ∀ (s : Finset ι) (I' : ℝ≥0∞),
      Comm.quantumInfo (J' s) (pushed (compress J (J' s) (headChannel b s)) ρ) I' → I' ≤ C) :
    I ≤ C := by
  obtain ⟨a, d, σ, ha, hd, hσ, rfl⟩ := hI
  apply (relative_le_liminf_headChannel b J E' J' ρ σ).trans
  refine (Filter.liminf_le_liminf (Eventually.of_forall fun s => hbound s _ ?_)).trans_eq
    (liminf_const C)
  let Q := headChannel b s
  exact ⟨a, pushed Q d, pushed (compress J (J' s) Q) σ,
    pushed_left J (J' s) Q ha, pushed_right J (J' s) Q hd, pushed_product J (J' s) Q hσ, rfl⟩

end QG.Scalar.Laboratory.ReferenceCompression
