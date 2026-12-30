import QG.Scalar.BlackHoles.Records.Memory.Units
import QG.Scalar.BlackHoles.Records.Memory.Processing
import QG.Witness.Split

/-! A tensor presentation indexed by a prescribed bijection of the actual register. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel Recognition Witness

variable {H K L M : Hilbert}

def swapLegs (J : Split H K L) : Split K H L where
  pair y x := J.pair x y
  inner a b c d := (J.inner b a d c).trans (mul_comm _ _)
  full := J.full.mono (Submodule.span_mono (by
    rintro _ ⟨x,y,rfl⟩
    exact ⟨y,x,rfl⟩))
  left := J.right
  right := J.left
  first A y x := J.second A x y
  second A y x := J.first A x y

theorem split_commute (J : Split H K L) (X : Op H) (Y : Op K) :
    Commute (J.left.pull X) (J.right.pull Y) := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  simp only [mul_apply_eq_comp, J.first, J.second]

private theorem transported_apply (U : Unitary M L) (C : Channel L H) (T : Op H) (x : M.E) :
    (postChannel (inclusionChannel U.toLinearIsometry) C).pull T x =
      U.symm (C.pull T (U x)) := by
  simp only [postChannel_pull, inclusionChannel, twoBranch, add_apply, sandwichZero, add_zero]
  change U.toLinearIsometry.toContinuousLinearMap.adjoint (C.pull T (U x)) = _
  have he : U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
  rw [he]
  rfl

def transportSplit (J : Split H K L) (U : Unitary M L) : Split H K M where
  pair x y := U.symm (J.pair x y)
  inner a b c d := (U.symm.inner_map_map _ _).trans (J.inner a b c d)
  full := by
    let S := Submodule.span ℂ {v | ∃ x y, v = U.symm (J.pair x y)}
    have hs : Submodule.span ℂ {v | ∃ x y, v = J.pair x y} ≤
        S.comap U.symm.toLinearEquiv.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      exact Submodule.subset_span ⟨x,y,rfl⟩
    intro x
    have hm := image_closure_subset_closure_image U.symm.continuous
      (s := (Submodule.span ℂ {v | ∃ x y, v = J.pair x y} : Set L.E))
    apply closure_mono _ (hm ⟨U x, J.full _, U.symm_apply_apply x⟩)
    rintro _ ⟨z,hz,rfl⟩
    exact hs hz
  left := postChannel (inclusionChannel U.toLinearIsometry) J.left
  right := postChannel (inclusionChannel U.toLinearIsometry) J.right
  first T x y := by rw [transported_apply, U.apply_symm_apply, J.first]
  second T x y := by rw [transported_apply, U.apply_symm_apply, J.second]

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

theorem ket_total (ι : Type) [Fintype ι] : Total (@ket ι _) := by
  apply (totalSpan _).mpr
  change Dense (Submodule.span ℂ (Set.range (EuclideanSpace.basisFun ι ℂ).toBasis) :
    Set (EuclideanSpace ℂ ι))
  rw [Module.Basis.span_eq]
  exact dense_univ

private theorem pair_mem_span (J : Split (Register α) K L) (S : Submodule ℂ L.E) (y : K.E)
    (h : ∀ i : α, J.pair (ket i) y ∈ S) (x : (Register α).E) : J.pair x y ∈ S := by
  change pairWith J y x ∈ S
  rw [← (EuclideanSpace.basisFun α ℂ).sum_repr x, map_sum]
  exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (h i)

omit [Fintype ι] in
theorem pair_ket_total (e : ι ≃ α × β) (J : Split (Register α) (Register β) L) :
    Total (fun i => J.pair (ket (e i).1) (ket (e i).2)) := by
  apply (totalSpan _).mpr
  apply J.full.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  refine pair_mem_span J _ y (fun i => ?_) x
  refine pair_mem_span (swapLegs J) _ (ket i) (fun j => ?_) y
  apply Submodule.subset_span
  exact ⟨e.symm (i,j),by simp [swapLegs]⟩

private theorem registerSplit_exists (e : ι ≃ α × β) :
    ∃ J : Split (Register α) (Register β) (Register ι),
      ∀ i, J.pair (ket (e i).1) (ket (e i).2) = ket i := by
  obtain ⟨L,⟨J⟩⟩ := hasSplit (Register α) (Register β)
  obtain ⟨U,hU⟩ := totalEquiv (ket_total ι) (pair_ket_total e J) (by
    ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, J.inner, ket_inner, ket_inner, ket_inner]
    rw [← e.injective.eq_iff (a := i) (b := j), Prod.ext_iff]
    by_cases hij : (e i).1 = (e j).1 <;> simp [hij])
  exact ⟨transportSplit J U,fun i => U.symm_apply_eq.mpr (hU i).symm⟩

def registerSplit (e : ι ≃ α × β) :
    Split (Register α) (Register β) (Register ι) :=
  (registerSplit_exists e).choose

theorem registerSplit_ket (e : ι ≃ α × β) (i : ι) :
    (registerSplit e).pair (ket (e i).1) (ket (e i).2) = ket i :=
  (registerSplit_exists e).choose_spec i

theorem registerSplit_entry (e : ι ≃ α × β) (T : Op (Register α)) (i j : ι) :
    ⟪ket i, (registerSplit e).left.pull T (ket j)⟫_ℂ =
      if (e i).2 = (e j).2 then ⟪ket (e i).1, T (ket (e j).1)⟫_ℂ else 0 := by
  rw [← registerSplit_ket e i, ← registerSplit_ket e j, (registerSplit e).first,
    (registerSplit e).inner, ket_inner, mul_ite, mul_one, mul_zero]

end QG.Scalar.Records
