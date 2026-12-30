import QG.Recognition.Total

/-! A dominated kernel is the compression of the Gram kernel by a positive
contraction. On a total family, invariance is equivalent to commutation. -/

noncomputable section
open Finsupp
open scoped InnerProductSpace ComplexOrder
namespace QG.Recognition

variable {X H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem formSub (K L : Matrix X X ℂ) (f g : X →₀ ℂ) :
    form (K - L) f g = form K f g - form L f g := by
  simp only [form, Finsupp.sum, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

theorem dominatedGram (v : X → H) (w : X → F) :
    (Matrix.gram ℂ v - Matrix.gram ℂ w).PosSemidef ↔
      ∀ f, ‖linearCombination ℂ w f‖ ≤ ‖linearCombination ℂ v f‖ := by
  have h (f : X →₀ ℂ) :
      0 ≤ form (Matrix.gram ℂ v - Matrix.gram ℂ w) f f ↔
        ‖linearCombination ℂ w f‖ ≤ ‖linearCombination ℂ v f‖ := by
    rw [formSub, form_gram, form_gram, sub_nonneg, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.le_def]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)
  exact ⟨fun hp f => (h f).mp (hp.2 f),
    fun hp => ⟨(Matrix.isHermitian_gram ℂ v).sub (Matrix.isHermitian_gram ℂ w),
      fun f => (h f).mpr (hp f)⟩⟩

theorem dominatedOperator [CompleteSpace H] {v : X → H} (hv : Total v)
    (L : Matrix X X ℂ) (hl : L.PosSemidef) (hd : (Matrix.gram ℂ v - L).PosSemidef) :
    ∃ T : H →L[ℂ] H, T.IsPositive ∧ ‖T‖ ≤ 1 ∧ ∀ i j, L i j = ⟪v i, T (v j)⟫_ℂ := by
  let K : Kernel X := ⟨L, hl⟩
  have hg : Matrix.gram ℂ K.vector = L := Matrix.ext K.inner_vector
  have hc : ∀ f, ‖linearCombination ℂ K.vector f‖ ≤ 1 * ‖linearCombination ℂ v f‖ := by
    simp only [one_mul]
    exact (dominatedGram _ _).mp (hg.symm ▸ hd)
  let B := (linearCombination ℂ K.vector).extendOfNorm (linearCombination ℂ v)
  have hb : ‖B‖ ≤ 1 :=
    B.opNorm_le_bound zero_le_one (LinearMap.norm_extendOfNorm_apply_le hv 1 hc)
  have hB (i : X) : B (v i) = K.vector i := by
    have h := LinearMap.extendOfNorm_eq hv ⟨1, hc⟩ (single i 1)
    simpa only [linearCombination_single, one_smul] using h
  refine ⟨B.adjoint.comp B, B.isPositive_adjoint_comp_self, ?_, ?_⟩
  · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hb
  · intro i j
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hB, hB]
    exact (K.inner_vector i j).symm

theorem invariantIffCommutes {v : X → H} (hv : Total v)
    {L : Matrix X X ℂ} {T : H →L[ℂ] H} (he : ∀ i j, L i j = ⟪v i, T (v j)⟫_ℂ)
    (U : H →ₗᵢ[ℂ] H) (hu : Function.Surjective U)
    (p : X → X) (hp : ∀ i, U (v i) = v (p i)) :
    (∀ i j, L (p i) (p j) = L i j) ↔ ∀ x, T (U x) = U (T x) := by
  constructor
  · intro hinv
    have h : T.comp U.toContinuousLinearMap = U.toContinuousLinearMap.comp T := by
      apply onTotal hv
      intro j
      obtain ⟨y, hy⟩ := hu (T (U (v j)))
      change T (U (v j)) = U (T (v j))
      rw [← hy]
      congr 1
      apply eqByTotal hv
      intro i
      rw [← U.inner_map_map, hy, hp, hp, ← he, hinv, he]
    exact fun x => DFunLike.congr_fun h x
  · intro h i j
    rw [he, ← hp, ← hp, h, U.inner_map_map, he]

theorem domination (K : Kernel X) : QG.Targets.Domination K := by
  intro L hl hd
  have hg : Matrix.gram ℂ K.vector = K.matrix := Matrix.ext K.inner_vector
  obtain ⟨T, ht, hb, he⟩ := dominatedOperator K.total L hl (by rw [hg]; exact hd)
  exact ⟨T, ht, hb, he, fun p hp hs =>
    invariantIffCommutes K.total he _ hs p (K.lift_vector p hp)⟩

end QG.Recognition
