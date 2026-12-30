import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAlgebra
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! Adjoint closure of the finite-mode squares. The adjoint
contraction is obtained from the same annihilation commutator. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem hit_adj_mul (A B : Op completedHilbert) :
    (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp _ _

theorem newtonHitAlgebra_adjoint {V : Set Space3} {A : ℕ → Op completedHilbert}
    (h : A ∈ newtonHitAlgebra V) :
    (fun m => (A m).adjoint) ∈ newtonHitAlgebra V := by
  unfold newtonHitAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨_,hf,hV,rfl|rfl⟩ := hA
    · exact newtonHitAlgebra_raise hf hV
    · simp only [ContinuousLinearMap.adjoint_adjoint]
      exact newtonHitAlgebra_lower hf hV
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    have h : (fun m : ℕ => ((z • (1 : ℕ → Op completedHilbert)) m).adjoint) =
        conj z • (1 : ℕ → Op completedHilbert) := by
      funext m
      simp only [Pi.smul_apply, Pi.one_apply, ← ContinuousLinearMap.star_eq_adjoint,
        star_smul, star_one, Complex.star_def]
    rw [h]
    exact (newtonHitAlgebra V).toSubmodule.smul_mem _ (newtonHitAlgebra V).one_mem
  | add A B _ _ hA hB =>
    simp only [Pi.add_apply,map_add]
    exact (newtonHitAlgebra V).add_mem hA hB
  | mul A B _ _ hA hB =>
    simp only [Pi.mul_apply,hit_adj_mul]
    exact (newtonHitAlgebra V).mul_mem hB hA

theorem newtonHitSpace_adjoint {V : Set Space3} {n : ℕ} {A : Op completedHilbert}
    (h : A ∈ newtonHitSpace V n) : A.adjoint ∈ newtonHitSpace V n := by
  refine newtonHitSpace_map (fun X => X.adjoint) (by
    simp only [← ContinuousLinearMap.star_eq_adjoint]
    exact continuous_star) ?_ h
  rintro X ⟨B,hB,hX⟩
  apply newtonHitSpace_mem (newtonHitAlgebra_adjoint hB)
  filter_upwards [hX] with m hm
  simpa only [hit_adj_mul,newtonHitQ_adj,mul_assoc] using congrArg ContinuousLinearMap.adjoint hm

theorem newtonHitBracket_adjoint {c : Constants} (D : NewtonLocalGroup c) (n : ℕ)
    (A : Op completedHilbert) :
    newtonHitBracket D n A.adjoint = -(newtonHitBracket D n A).adjoint := by
  simp only [newtonHitBracket,map_sub,hit_adj_mul,newtonHitQ_adj,
    ContinuousLinearMap.adjoint_adjoint,neg_sub,mul_assoc]

end QG.Scalar.Laboratory
