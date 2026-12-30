import QG.Scalar.BlackHoles.Binding.Pressure.PressureMarginal
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Construct the right singular projection used by pressure localization by
applying the finite-dimensional spectral theorem on the support of the analysis map. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
/-- A positive singular threshold selects the eigenvectors of the compressed Gram
operator with eigenvalue at least the squared threshold. On the selected span
there is a lower bound on every vector, and the rejected operator has norm at
most the threshold. The finite support must contain the orthogonal complement
of the kernel of the original analysis map. -/
theorem pressure_threshold_of_finite_support (A : E →L[ℂ] F) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] (hV : Vᗮ ≤ A.ker) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S),
      S ≤ V ∧ (∀ v ∈ S, τ * ‖v‖ ≤ ‖A v‖) ∧
        ‖A.comp (1 - S.starProjection)‖ ≤ τ := by
  let R := A.comp V.subtypeL
  let B := R.adjoint.comp R
  have hB : B.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪R.adjoint (R x), y⟫_ℂ = ⟪x, R.adjoint (R y)⟫_ℂ
    rw [R.adjoint_inner_left, R.adjoint_inner_right]
  let b := hB.eigenvectorBasis (n := Module.finrank ℂ V) rfl
  let squaredValue := hB.eigenvalues (n := Module.finrank ℂ V) rfl
  let high := {i : Fin (Module.finrank ℂ V) // τ ^ 2 ≤ squaredValue i}
  let selected (i : high) : E := b i.1
  let S := Submodule.span ℂ (Set.range selected)
  have hSV : S ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i.1).property)
  let : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSV
  have energy (x : V) : ‖R x‖ ^ 2 = ∑ i, squaredValue i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [R.apply_norm_sq_eq_inner_adjoint_right]
    change (⟪x, B x⟫_ℂ).re = _
    rw [← b.sum_inner_mul_inner x (B x), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hB.eigenvectorBasis_apply_self_apply rfl x i
    change b.repr (B x) i = (squaredValue i : ℂ) * b.repr x i at h
    simp only [b.repr_apply_apply] at h
    rw [h, mul_left_comm, ← inner_conj_symm x (b i), Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  have lower (v : E) (hv : v ∈ S) : τ * ‖v‖ ≤ ‖A v‖ := by
    let x : V := ⟨v, hSV hv⟩
    change τ * ‖x‖ ≤ ‖R x‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, energy, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : τ ^ 2 ≤ squaredValue i
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · have hker : S ≤ (innerSL ℂ (b i : E)).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change ⟪b i, b j.1⟫_ℂ = 0
        exact b.orthonormal.inner_eq_zero (fun hij => hi (hij.symm ▸ j.property))
      have hz : ⟪b i, x⟫_ℂ = 0 := hker hv
      simp [hz]
  have upper (v : E) (hv : v ∈ Sᗮ) : ‖A v‖ ≤ τ * ‖v‖ := by
    let x := V.orthogonalProjectionOnto v
    have hx : A v = R x := by
      have hz : A (v - V.starProjection v) = 0 :=
        hV (V.sub_starProjection_mem_orthogonal v)
      rwa [map_sub, sub_eq_zero] at hz
    rw [hx]
    have hb : ‖R x‖ ≤ τ * ‖x‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg hτ.le (norm_nonneg _))
      rw [mul_pow, energy, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : τ ^ 2 ≤ squaredValue i
      · have hz : ⟪b i, x⟫_ℂ = 0 := by
          change ⟪b i, V.orthogonalProjectionOnto v⟫_ℂ = 0
          rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left]
          exact (S.mem_orthogonal v).mp hv _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        simp [hz]
      · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
    exact hb.trans (mul_le_mul_of_nonneg_left (V.norm_orthogonalProjectionOnto_apply_le v) hτ.le)
  refine ⟨S, inferInstance, hSV, lower, ContinuousLinearMap.opNorm_le_bound _ hτ.le ?_⟩
  intro v
  have he : (1 - S.starProjection : E →L[ℂ] E) = Sᗮ.starProjection := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact S.id_eq_sum_starProjection_self_orthogonalComplement
  rw [he, ContinuousLinearMap.comp_apply]
  exact (upper _ (Sᗮ.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (Sᗮ.norm_starProjection_apply_le v) hτ.le)

/-- If the analysis map has finite rank, projecting its adjoint's input onto
the analysis map's range preserves the adjoint's output. Its adjoint range is
therefore a finite-dimensional support for the right singular decomposition. -/
theorem pressure_threshold_of_finite_rank (A : E →L[ℂ] F)
    [FiniteDimensional ℂ A.range] {τ : ℝ} (hτ : 0 < τ) :
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S),
      S ≤ A.adjoint.range ∧ (∀ v ∈ S, τ * ‖v‖ ≤ ‖A v‖) ∧
        ‖A.comp (1 - S.starProjection)‖ ≤ τ := by
  let T := A.adjoint.toLinearMap.comp A.range.subtype
  have hsub : A.adjoint.range ≤ T.range := by
    rintro _ ⟨w, rfl⟩
    refine ⟨A.range.orthogonalProjectionOnto w, ?_⟩
    change A.adjoint (A.range.starProjection w) = A.adjoint w
    have horth := A.range.sub_starProjection_mem_orthogonal w
    rw [A.orthogonal_range] at horth
    change A.adjoint (w - A.range.starProjection w) = 0 at horth
    rwa [map_sub, sub_eq_zero, eq_comm] at horth
  let : FiniteDimensional ℂ T.range := inferInstanceAs (FiniteDimensional ℂ T.range)
  let : FiniteDimensional ℂ A.adjoint.range := Submodule.finiteDimensional_of_le hsub
  exact pressure_threshold_of_finite_support A A.adjoint.range
    (by rw [A.adjoint.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]) hτ

/-- The compression projection with finite-dimensional range is the only
finite-dimensional input. The resulting subspace satisfies both hypotheses
used by `pressure_localization_marginal`. -/
theorem pressure_compressed_threshold (K : E →L[ℂ] F) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] (L : E →L[ℂ] E) {τ : ℝ} (hτ : 0 < τ) :
    let A := K.comp (U.starProjection.comp L)
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S),
      (∀ i, τ ≤ ‖A (stdOrthonormalBasis ℂ S i : E)‖) ∧
        ‖A.comp (1 - S.starProjection)‖ ≤ τ := by
  dsimp only
  let A := K.comp (U.starProjection.comp L)
  let T := K.toLinearMap.comp U.subtype
  have hsub : A.range ≤ T.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨U.starProjection (L v), U.starProjection_apply_mem _⟩, rfl⟩
  let : FiniteDimensional ℂ T.range := inferInstanceAs (FiniteDimensional ℂ T.range)
  let : FiniteDimensional ℂ A.range := Submodule.finiteDimensional_of_le hsub
  obtain ⟨S, hS, _, hlo, hup⟩ := pressure_threshold_of_finite_rank A hτ
  refine ⟨S, hS, fun i => ?_, hup⟩
  have h := hlo (stdOrthonormalBasis ℂ S i : E) (stdOrthonormalBasis ℂ S i).property
  simpa only [show ‖(stdOrthonormalBasis ℂ S i : E)‖ = 1 from
    (stdOrthonormalBasis ℂ S).norm_eq_one i, mul_one] using h

/-- The threshold construction supplies the singular projection with its rank
bound from the finite compression's energy budget. -/
theorem pressure_compressed_threshold_rank (K : E →L[ℂ] F) (U : Submodule ℂ E)
    [FiniteDimensional ℂ U] (L : E →L[ℂ] E) (hL : ‖L‖ ≤ 1) {τ budget : ℝ}
    (hτ : 0 < τ) (hbudget : ∑ j, ‖K (stdOrthonormalBasis ℂ U j : E)‖ ^ 2 ≤ budget) :
    let A := K.comp (U.starProjection.comp L)
    ∃ (S : Submodule ℂ E) (_ : FiniteDimensional ℂ S),
      (Module.finrank ℂ S : ℝ) ≤ budget / τ ^ 2 ∧
        (∀ i, τ ≤ ‖A (stdOrthonormalBasis ℂ S i : E)‖) ∧
        ‖A.comp (1 - S.starProjection)‖ ≤ τ := by
  obtain ⟨S, hS, hlo, hup⟩ := pressure_compressed_threshold K U L hτ
  exact ⟨S, hS, pressure_singular_rank_le K U S L hL hτ hlo hbudget, hlo, hup⟩

/-- The rank consumer applied to a two-dimensional analysis with a rank-one
coordinate compression. At threshold `3/4` the output projection has exactly
one dimension, with the required estimate on its complement. -/
theorem pressure_threshold_two_coordinates :
    let H := EuclideanSpace ℂ (Fin 2)
    let e : H := EuclideanSpace.basisFun (Fin 2) ℂ 0
    let U := ℂ ∙ e
    ∃ (S : Submodule ℂ H) (_ : FiniteDimensional ℂ S),
      Module.finrank ℂ S = 1 ∧
        (∀ i, (3 : ℝ) / 4 ≤ ‖U.starProjection (stdOrthonormalBasis ℂ S i : H)‖) ∧
        ‖U.starProjection.comp (1 - S.starProjection)‖ ≤ (3 : ℝ) / 4 := by
  dsimp only
  let H := EuclideanSpace ℂ (Fin 2)
  let e : H := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let U := ℂ ∙ e
  let I := ContinuousLinearMap.id ℂ H
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0
  have hU : Module.finrank ℂ U = 1 := finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he]; norm_num))
  have hbudget : ∑ i, ‖I (stdOrthonormalBasis ℂ U i : H)‖ ^ 2 ≤ 1 := by
    have hn (i : Fin (Module.finrank ℂ U)) : ‖(stdOrthonormalBasis ℂ U i : H)‖ = 1 :=
      (stdOrthonormalBasis ℂ U).norm_eq_one i
    simp only [I, ContinuousLinearMap.id_apply, hn, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hU, Nat.cast_one, le_refl]
  obtain ⟨S, hS, hrank, hlo, hup⟩ := pressure_compressed_threshold_rank I U I
    (by simp [I]) (by norm_num : (0 : ℝ) < 3 / 4) hbudget
  have hcomp : I.comp (U.starProjection.comp I) = U.starProjection := by
    simp only [I, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  simp only [hcomp] at hlo hup
  have hle : Module.finrank ℂ S ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ (Module.finrank ℂ S : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    norm_num at hrank
    linarith
  have hpos : 0 < Module.finrank ℂ S := by
    by_contra! h
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hpzero : S.starProjection = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have hm : S.starProjection v ∈ S := S.starProjection_apply_mem v
      simpa only [hbot, Submodule.mem_bot, zero_apply] using hm
    rw [hpzero, sub_zero] at hup
    change ‖U.starProjection.comp I‖ ≤ (3 : ℝ) / 4 at hup
    rw [show U.starProjection.comp I = U.starProjection from ContinuousLinearMap.comp_id _] at hup
    have hprobe := U.starProjection.le_opNorm e
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self e), he,
      mul_one] at hprobe
    linarith
  exact ⟨S, hS, le_antisymm hle hpos, hlo, hup⟩

end QG.Scalar.Binding
