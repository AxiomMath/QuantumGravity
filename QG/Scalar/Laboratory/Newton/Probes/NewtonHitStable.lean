import QG.Scalar.Laboratory.Newton.Probes.NewtonHitAlgebra
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSquare

/-! Stabilization of the two sides of a count square for every
finite polynomial. A larger intermediate count absorbs products. -/

noncomputable section

open Set Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem hit_support_left {n m : ℕ} (h : n ≤ m)
    {A : Op completedHilbert} (hA : newtonHitQ n * A = A) :
    newtonHitQ m * A = A := by
  calc
    _ = newtonHitQ m * (newtonHitQ n * A) := by rw [hA]
    _ = _ := by rw [← mul_assoc,(newtonHitQ_mul h).2,hA]

private theorem hit_support_right {n m : ℕ} (h : n ≤ m)
    {A : Op completedHilbert} (hA : A * newtonHitQ n = A) :
    A * newtonHitQ m = A := by
  calc
    _ = A * newtonHitQ n * newtonHitQ m := by rw [hA]
    _ = _ := by rw [mul_assoc,(newtonHitQ_mul h).1,hA]

private def HitStable (A : ℕ → Op completedHilbert) : Prop :=
  ∀ n, ∃ k, ∃ X Y : Op completedHilbert,
    newtonHitQ k * X = X ∧ Y * newtonHitQ k = Y ∧
    ∀ᶠ m in atTop, A m * newtonHitQ n = X ∧ newtonHitQ n * A m = Y

private theorem hit_stable_lower {f : Amp} (hf : Amplitude f) :
    HitStable (fun m => newtonHitLower m hf) := by
  intro n
  refine ⟨n+1,newtonHitLower n hf,newtonHitLower (n+1) hf,?_,
    newtonHitLower_right le_rfl hf,?_⟩
  · have h := newtonHitLower_left (Nat.lt_succ_self (n+1)) hf
    calc
      _ = newtonHitQ (n+1) * (newtonHitLower (n+2) hf * newtonHitQ n) := by
        rw [newtonHitLower_right (by omega)]
      _ = _ := by rw [← mul_assoc,h,newtonHitLower_right (by omega)]
  · filter_upwards [eventually_gt_atTop n] with m hm
    exact ⟨newtonHitLower_right hm.le hf,newtonHitLower_left hm hf⟩

private theorem hit_stable_adjoint {A : ℕ → Op completedHilbert} (h : HitStable A) :
    HitStable (fun m => (A m).adjoint) := by
  have adj (S T : Op completedHilbert) : (S*T).adjoint = T.adjoint * S.adjoint :=
    ContinuousLinearMap.adjoint_comp _ _
  intro n
  obtain ⟨k,X,Y,hX,hY,hA⟩ := h n
  refine ⟨k,Y.adjoint,X.adjoint,?_,?_,?_⟩
  · simpa only [adj,newtonHitQ_adj] using congrArg ContinuousLinearMap.adjoint hY
  · simpa only [adj,newtonHitQ_adj] using congrArg ContinuousLinearMap.adjoint hX
  filter_upwards [hA] with m hm
  constructor
  · simpa only [adj,newtonHitQ_adj] using congrArg ContinuousLinearMap.adjoint hm.2
  · simpa only [adj,newtonHitQ_adj] using congrArg ContinuousLinearMap.adjoint hm.1

private theorem hit_stable_add {A B : ℕ → Op completedHilbert}
    (hA : HitStable A) (hB : HitStable B) : HitStable (A+B) := by
  intro n
  obtain ⟨i,X,Y,hX,hY,h⟩ := hA n
  obtain ⟨j,R,S,hR,hS,g⟩ := hB n
  refine ⟨max i j,X+R,Y+S,?_,?_,?_⟩
  · rw [mul_add,hit_support_left (le_max_left _ _) hX,hit_support_left (le_max_right _ _) hR]
  · rw [add_mul,hit_support_right (le_max_left _ _) hY,hit_support_right (le_max_right _ _) hS]
  filter_upwards [h,g] with m hm gm
  simp only [Pi.add_apply,add_mul,mul_add,hm,gm,and_self]

private theorem hit_stable_mul {A B : ℕ → Op completedHilbert}
    (hA : HitStable A) (hB : HitStable B) : HitStable (A*B) := by
  intro n
  obtain ⟨i,_,Y,_,hY,h⟩ := hA n
  obtain ⟨j,R,_,hR,_,g⟩ := hB n
  obtain ⟨k,X,_,hX,_,h'⟩ := hA j
  obtain ⟨l,_,S,_,hS,g'⟩ := hB i
  refine ⟨max k l,X*R,Y*S,?_,?_,?_⟩
  · rw [← mul_assoc,hit_support_left (le_max_left _ _) hX]
  · rw [mul_assoc,hit_support_right (le_max_right _ _) hS]
  filter_upwards [h,g,h',g'] with m hm gm hm' gm'
  rw [Pi.mul_apply]
  constructor
  · rw [mul_assoc,gm.1,← hm'.1,mul_assoc,hR]
  · rw [← mul_assoc,hm.2,← gm'.2,← mul_assoc,hY]

/-- At each input and output count the same two restrictions hold for
every sufficiently high auxiliary cutoff. -/
theorem newtonHitAlgebra_stable {V : Set Space3} {A : ℕ → Op completedHilbert}
    (h : A ∈ newtonHitAlgebra V) :
    ∀ n, ∃ k, ∃ X Y : Op completedHilbert,
      newtonHitQ k * X = X ∧ Y * newtonHitQ k = Y ∧
      ∀ᶠ m in atTop, A m * newtonHitQ n = X ∧ newtonHitQ n * A m = Y := by
  change HitStable A
  unfold newtonHitAlgebra at h
  induction h using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨_,hf,_,rfl|rfl⟩ := hA
    · exact hit_stable_lower hf
    · exact hit_stable_adjoint (hit_stable_lower hf)
  | algebraMap z =>
    intro n
    have hid := (newtonHitQ_mul (le_refl n)).1
    refine ⟨n,z • newtonHitQ n,z • newtonHitQ n,?_,?_,?_⟩
    · rw [mul_smul_comm,hid]
    · rw [smul_mul_assoc,hid]
    refine Eventually.of_forall fun m => ?_
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Pi.smul_apply,Pi.one_apply,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,and_self]
  | add _ _ _ _ hA hB => exact hit_stable_add hA hB
  | mul _ _ _ _ hA hB => exact hit_stable_mul hA hB

/-- Uniformly for all higher choices of intermediate square, these are
the two support identities needed in the product rule. -/
theorem newtonHitAlgebra_sides {V : Set Space3} {A : ℕ → Op completedHilbert}
    (h : A ∈ newtonHitAlgebra V) (n : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ m in atTop,
      newtonHitQ k * (A m * newtonHitQ n) = A m * newtonHitQ n ∧
        newtonHitQ n * A m * newtonHitQ k = newtonHitQ n * A m := by
  obtain ⟨l,_,_,hX,hY,hA⟩ := newtonHitAlgebra_stable h n
  filter_upwards [eventually_ge_atTop l] with k hk
  filter_upwards [hA] with m hm
  rw [hm.1,hm.2]
  exact ⟨hit_support_left hk hX,hit_support_right hk hY⟩

end QG.Scalar.Laboratory
