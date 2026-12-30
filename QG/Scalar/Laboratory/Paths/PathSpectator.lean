import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! The commutant of an irreducible coordinate action on the physical factor. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Recognition Witness Records

variable {M S H : Hilbert} (F : Split M S H)

private theorem pairWith_adjoint_left (A : Op M) (t : S.E) (x : H.E) :
    (pairWith F t).adjoint (F.left.pull A x) = A ((pairWith F t).adjoint x) := by
  let P := (pairWith F t).adjoint
  have h : P.comp (F.left.pull A) = A.comp P := by
    apply onTotal (pairTotal F)
    rintro ⟨a,s⟩
    simp only [ContinuousLinearMap.comp_apply, F.first, P, pairWith_adjoint, map_smul]
  exact DFunLike.congr_fun h x

variable {ι : Type*} (W : ι → Op M)
  (hirred : ∀ T : Op M, (∀ i, Commute T (W i)) → ∃ a : ℂ, ∀ v, T v = a • v)

include hirred in
/-- Every bounded operator commuting with the full physical coordinate
action acts on the spectator. The spectator operator is the actual
compression against any one unit vector of the coordinate space. -/
theorem pathSpectator_of_commutes (g : M.E) (hg : ‖g‖ = 1) (C : Op H)
    (hC : ∀ i, Commute C (F.left.pull (W i))) :
    ∃ D : Op S, C = F.right.pull D := by
  let V := pairWith (swapLegs F) g
  let D : Op S := V.adjoint.comp (C.comp V)
  have ham (s t : S.E) : ∃ a : ℂ, ∀ v : M.E,
      (pairWith F t).adjoint (C (F.pair v s)) = a • v := by
    let T : Op M := (pairWith F t).adjoint.comp (C.comp (pairWith F s))
    have hT (i : ι) : Commute T (W i) := by
      apply ContinuousLinearMap.ext
      intro v
      change (pairWith F t).adjoint (C (F.pair (W i v) s)) =
        W i ((pairWith F t).adjoint (C (F.pair v s)))
      have hc := DFunLike.congr_fun (hC i).eq (F.pair v s)
      change C (F.left.pull (W i) (F.pair v s)) = F.left.pull (W i) (C (F.pair v s)) at hc
      rw [← F.first, hc]
      exact pairWith_adjoint_left F _ _ _
    exact hirred T hT
  refine ⟨D, onTotal (pairTotal F) ?_⟩
  rintro ⟨v,s⟩
  rw [F.second]
  apply eqByTotal (pairTotal F)
  rintro ⟨u,t⟩
  obtain ⟨a, ha⟩ := ham s t
  have hprod (u' v' : M.E) :
      ⟪F.pair u' t, C (F.pair v' s)⟫_ℂ = a * ⟪u',v'⟫_ℂ := by
    change ⟪pairWith F t u', C (F.pair v' s)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ha, inner_smul_right]
  have hD : ⟪t,D s⟫_ℂ = a := by
    change ⟪t,V.adjoint (C (V s))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪F.pair g t, C (F.pair g s)⟫_ℂ = _
    rw [hprod, inner_self_eq_norm_sq_to_K, hg, RCLike.ofReal_one, one_pow, mul_one]
  rw [hprod, F.inner, hD, mul_comm]

end QG.Scalar.Laboratory
