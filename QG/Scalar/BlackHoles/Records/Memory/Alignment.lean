import QG.Witness.Split
import QG.Registration.Span

/-! Finite-dimensional unitary extension and alignment of purification columns. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Records
open QG.ScalarModel QG.Registration

variable {H K L : Hilbert} {ι : Type}

/-- Equal Gram matrices give a unitary on a common finite-dimensional ambient space. -/
theorem unitary_of_gram [FiniteDimensional ℂ K.E] (x y : ι → K.E)
    (hg : Matrix.gram ℂ x = Matrix.gram ℂ y) : ∃ U : Unitary K K, ∀ i, U (x i) = y i := by
  let X := LinearMap.range (Finsupp.linearCombination ℂ x)
  let Y := LinearMap.range (Finsupp.linearCombination ℂ y)
  let f : X →ₗᵢ[ℂ] K.E := Y.subtypeₗᵢ.comp (spanEquiv hg).toLinearIsometry
  let U : Unitary K K := LinearIsometryEquiv.ofSurjective f.extend
    (LinearMap.surjective_of_injective f.extend.injective)
  refine ⟨U, fun i => ?_⟩
  let c := Finsupp.single i (1 : ℂ)
  let u : X := (Finsupp.linearCombination ℂ x).rangeRestrict c
  have hu : (u : K.E) = x i := by simp [u, c]
  change f.extend (x i) = y i
  rw [← hu, LinearIsometry.extend_apply f u]
  change ((spanEquiv hg u : Y) : K.E) = y i
  rw [show spanEquiv hg u = (Finsupp.linearCombination ℂ y).rangeRestrict c from
    spanEquiv_apply hg c]
  simp [c]

private abbrev hilbertSum (H K : Hilbert) : Hilbert := .mk (WithLp 2 (H.E × K.E))

private theorem finiteDimensional_hilbertSum (H K : Hilbert)
    [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E] :
    FiniteDimensional ℂ (hilbertSum H K).E :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (H.E × K.E)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (H.E × K.E)).injective

private def sumLeft (H K : Hilbert) : Iso H (hilbertSum H K) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (H.E × K.E)).symm.toLinearMap.comp
    (LinearMap.inl ℂ H.E K.E)
  norm_map' x := WithLp.norm_toLp_fst 2 H.E K.E x

private def sumRight (H K : Hilbert) : Iso K (hilbertSum H K) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (H.E × K.E)).symm.toLinearMap.comp
    (LinearMap.inr ℂ H.E K.E)
  norm_map' y := WithLp.norm_toLp_snd 2 H.E K.E y

private theorem gram_iso (U : Iso H K) (x : ι → H.E) :
    Matrix.gram ℂ (fun i => U (x i)) = Matrix.gram ℂ x := by
  ext i j
  rw [Matrix.gram_apply, Matrix.gram_apply, U.inner_map_map]

/-- Align two families of purification columns in a common finite-dimensional space. -/
theorem purification_alignment [FiniteDimensional ℂ K.E] [FiniteDimensional ℂ L.E]
    [FiniteDimensional ℂ H.E] [Fintype ι] (x : ι → K.E) (y : ι → L.E) (a b : ι → H.E)
    (hx : Matrix.gram ℂ x = Matrix.gram ℂ a) (hy : Matrix.gram ℂ y = Matrix.gram ℂ b) :
    ∃ (M : Hilbert) (U : Iso K M) (V : Iso L M), FiniteDimensional ℂ M.E ∧
      (∑ i, ‖U (x i) - V (y i)‖ ^ 2) = ∑ i, ‖a i - b i‖ ^ 2 := by
  let N := hilbertSum K L
  let M := hilbertSum H N
  have : FiniteDimensional ℂ N.E := finiteDimensional_hilbertSum K L
  have hM : FiniteDimensional ℂ M.E := finiteDimensional_hilbertSum H N
  let e : Iso H M := sumLeft H N
  let l : Iso K M := (sumRight H N).comp (sumLeft K L)
  let r : Iso L M := (sumRight H N).comp (sumRight K L)
  obtain ⟨U, hU⟩ := unitary_of_gram (K := M) (fun i => l (x i)) (fun i => e (a i))
    ((gram_iso l x).trans (hx.trans (gram_iso e a).symm))
  obtain ⟨V, hV⟩ := unitary_of_gram (K := M) (fun i => r (y i)) (fun i => e (b i))
    ((gram_iso r y).trans (hy.trans (gram_iso e b).symm))
  refine ⟨M, U.toLinearIsometry.comp l, V.toLinearIsometry.comp r, hM, ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  change ‖U (l (x i)) - V (r (y i))‖ ^ 2 = ‖a i - b i‖ ^ 2
  rw [hU i, hV i, ← map_sub, e.norm_map]

end QG.Scalar.Records
