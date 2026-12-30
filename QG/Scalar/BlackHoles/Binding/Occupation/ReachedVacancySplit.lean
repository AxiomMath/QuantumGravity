import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.MatrixEntries
import QG.Registration.Complement

/-! A transport of the physical split that matches the vacancy projection exactly. -/

noncomputable section

open QG.ScalarModel QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Binding.ReachedVacancySplit

open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor

private theorem left_pull_isStarProjection {H K L : Hilbert} (F : Split H K L)
    {P : Op H} (hP : IsStarProjection P) : IsStarProjection (F.left.pull P) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · change F.left.pull P * F.left.pull P = F.left.pull P
    apply onTotal (QG.Witness.pairTotal F)
    rintro ⟨a, b⟩
    have ha : P (P a) = P a := by
      simpa only [mul_apply_eq_comp] using congrArg (fun A : Op H => A a) hP.isIdempotentElem.eq
    simp only [mul_apply_eq_comp, F.first, ha]
  · rw [← QG.Witness.pullAdjoint, hP.isSelfAdjoint.adjoint_eq]

private theorem pair_orthonormal {H K L : Hilbert} (F : Split H K L)
    {v : H.E} (hv : ‖v‖ = 1) {e : ℕ → K.E} (he : Orthonormal ℂ e) :
    Orthonormal ℂ (fun n => F.pair v (e n)) := by
  apply orthonormal_iff_ite.mpr
  intro n m
  rw [F.inner, inner_self_eq_norm_sq_to_K, hv]
  simpa only [map_one, one_pow, one_mul] using orthonormal_iff_ite.mp he n m

private theorem submodule_infinite {H : Hilbert} (S : Submodule ℂ H.E)
    {e : ℕ → H.E} (he : Orthonormal ℂ e) (hS : ∀ n, e n ∈ S) :
    ¬ FiniteDimensional ℂ S := by
  intro hFinite
  let f (n : ℕ) : S := ⟨e n, hS n⟩
  have hf : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro n m
    change ⟪e n, e m⟫_ℂ = _
    exact orthonormal_iff_ite.mp he n m
  exact Module.Finite.not_linearIndependent_of_infinite f hf.linearIndependent

/-- Transport the given physical split so its left pull of the source projection
equals the target vacancy projection. The unitary pairs the entire range
and orthogonal kernel of the two projections. -/
theorem exists_split (X Y : Hilbert) (F : Split X X X) (P : Op X) (Q : Op Y)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hx : ∃ e : ℕ → X.E, Orthonormal ℂ e)
    (hp1 : ∃ v, ‖v‖ = 1 ∧ P v = v)
    (hp0 : ∃ v, ‖v‖ = 1 ∧ P v = 0)
    (hy1 : ∃ e : ℕ → Y.E, Orthonormal ℂ e ∧ ∀ n, Q (e n) = e n)
    (hy0 : ∃ e : ℕ → Y.E, Orthonormal ℂ e ∧ ∀ n, Q (e n) = 0) :
    ∃ D : Split X X Y, D.left.pull P = Q := by
  let R := F.left.pull P
  have hR : IsStarProjection R := left_pull_isStarProjection F hP
  let S := R.range
  let T := Q.range
  let : CompleteSpace S := (ContinuousLinearMap.IsIdempotentElem.isClosed_range hR.isIdempotentElem).completeSpace_coe
  let : CompleteSpace T := (ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ.isIdempotentElem).completeSpace_coe
  have hRS : R = S.starProjection := (isStarProjection_iff_eq_starProjection_range.mp hR).2
  have hQT : Q = T.starProjection := (isStarProjection_iff_eq_starProjection_range.mp hQ).2
  obtain ⟨x, hxOrtho⟩ := hx
  obtain ⟨v, hv, hvP⟩ := hp1
  obtain ⟨w, hw, hwP⟩ := hp0
  obtain ⟨y, hyOrtho, hyQ⟩ := hy1
  obtain ⟨z, hzOrtho, hzQ⟩ := hy0
  have hS : ¬ FiniteDimensional ℂ S := by
    refine submodule_infinite S (pair_orthonormal F hv hxOrtho) fun n => ?_
    refine ⟨F.pair v (x n), ?_⟩
    change F.left.pull P (F.pair v (x n)) = F.pair v (x n)
    rw [F.first, hvP]
  have hSperp : ¬ FiniteDimensional ℂ Sᗮ := by
    refine submodule_infinite Sᗮ (pair_orthonormal F hw hxOrtho) fun n => ?_
    apply (S.starProjection_apply_eq_zero_iff).mp
    rw [← hRS]
    change F.left.pull P (F.pair w (x n)) = 0
    rw [F.first, hwP]
    apply norm_eq_zero.mp
    simp [QG.Witness.pairNorm]
  have hT : ¬ FiniteDimensional ℂ T :=
    submodule_infinite T hyOrtho fun n => ⟨y n, hyQ n⟩
  have hTperp : ¬ FiniteDimensional ℂ Tᗮ := by
    refine submodule_infinite Tᗮ hzOrtho fun n => ?_
    apply (T.starProjection_apply_eq_zero_iff).mp
    rw [← hQT]
    exact hzQ n
  let V := QG.Registration.equivOfSeparableInfinite hT hS
  let W := QG.Registration.equivOfSeparableInfinite hTperp hSperp
  let U : Unitary Y X :=
    (T.orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdCongr 2 V W)).trans
      S.orthogonalDecomposition.symm
  have hU (a : Y.E) : U a =
      (V (T.orthogonalProjectionOnto a) : X.E) +
      (W (Tᗮ.orthogonalProjectionOnto a) : X.E) := by
    simp [U]
  have hIntertwine (a : Y.E) : R (U a) = U (Q a) := by
    rw [hU a, hU (Q a), hRS, hQT, map_add, Submodule.starProjection_mem_subspace_eq_self,
      (S.starProjection_apply_eq_zero_iff).mpr (W (Tᗮ.orthogonalProjectionOnto a)).property,
      Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (T.orthogonalProjectionOnto a).property,
      map_zero, Submodule.coe_zero]
  refine ⟨Records.transportSplit F U, ContinuousLinearMap.ext fun a => ?_⟩
  change (Records.transportSplit F U).left.pull P a = Q a
  rw [Records.transportSplit, transported_apply, hIntertwine, U.symm_apply_apply]

end QG.Scalar.Binding.ReachedVacancySplit
