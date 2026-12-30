import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Matrix units on one leg of a split generate exactly the pull range. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H K L : Hilbert}

theorem pairWith_adjoint (J : Split H K L) (x : H.E) (y z : K.E) :
    (pairWith J z).adjoint (J.pair x y) = ⟪z,y⟫_ℂ • x := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  exact (J.inner w z x y).trans (mul_comm _ _)

theorem right_outer (J : Split H K L) (y z : K.E) :
    J.right.pull (outer y z) = (pairWith J y).comp (pairWith J z).adjoint := by
  apply onTotal (pairTotal J)
  rintro ⟨a,b⟩
  rw [J.second, ContinuousLinearMap.comp_apply, pairWith_adjoint, map_smul,
    outer, InnerProductSpace.rankOne_apply]
  exact map_smul (pairWith (swapLegs J) a) _ _

/-- Recover the operator on the first factor by a single unit-vector slice. -/
theorem left_of_commute (J : Split H K L) (z : K.E) (hz : ‖z‖ = 1)
    (T : Op L) (h : ∀ Y, Commute T (J.right.pull Y)) :
    J.left.pull (sandwich (pairWith J z) T) = T := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  have he := DFunLike.congr_fun (h (outer y z)).eq (J.pair x z)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, J.second, outer,
    InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hz] at he
  simp only [one_pow, RCLike.ofReal_one, one_smul] at he
  rw [J.first]
  rw [he, ← show outer y z = InnerProductSpace.rankOne ℂ y z from rfl, right_outer]
  rfl

variable {α : Type} [Fintype α]

theorem generated_left (J : Split (Register α) K L) (z : K.E) (hz : ‖z‖ = 1) :
    Set.range J.left.pull = generated {S | ∃ i j : α, S = J.left.pull (mu i j)} := by
  ext T
  constructor
  · rintro ⟨X,rfl⟩ B hB
    rw [expand_mu X]
    simp only [map_sum, map_smul]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    exact (hB _ (Or.inl ⟨i,j,rfl⟩)).symm.smul_left _
  · intro hT
    refine ⟨_, left_of_commute J z hz T ?_⟩
    intro Y
    apply hT
    rintro _ (⟨i,j,rfl⟩ | ⟨_,⟨i,j,rfl⟩,rfl⟩)
    · exact (split_commute J _ Y).symm
    · dsimp only
      rw [← pullAdjoint]
      exact (split_commute J _ Y).symm

end QG.Scalar.Records
