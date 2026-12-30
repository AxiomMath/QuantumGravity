import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Scalar.BlackHoles.Records.Memory.Slices

/-! Tensor products of finite register readings. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ComplexConjugate

open QG.ScalarModel QG.Recognition QG.Scalar.Records

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private sum_mu_diagonal from QG.Scalar.BlackHoles.Records.Memory.Slices

private theorem stationTensorRead_units {α β : Type} [Fintype α] [Fintype β] (a b : α) :
    (registerSplit (Equiv.refl (α × β))).left.pull (mu a b) =
      ∑ z : β, mu (a,z) (b,z) := by
  apply op_ext_ket
  rintro ⟨i,v⟩ ⟨j,w⟩
  rw [registerSplit_entry]
  simp only [sum_apply, inner_sum]
  rw [Finset.sum_eq_single v]
  · by_cases hv : v = w
    · subst w
      have hv' : ((Equiv.refl (α × β)) (i,v)).2 = ((Equiv.refl (α × β)) (j,v)).2 := rfl
      rw [ite_eq_left hv']
      change ⟪ket i, mu a b (ket j)⟫_ℂ = ⟪ket (i,v), mu (a,v) (b,v) (ket (j,v))⟫_ℂ
      rw [ketEntry a b i j, ketEntry (a,v) (b,v) (i,v) (j,v)]
      simp
    · have hv' : ((Equiv.refl (α × β)) (i,v)).2 ≠ ((Equiv.refl (α × β)) (j,w)).2 := hv
      rw [ite_eq_right hv', ketEntry (a,v) (b,v) (i,v) (j,w)]
      exact (ite_eq_right (fun h => hv (congrArg Prod.snd h.2).symm)).symm
  · intro z _ hz
    rw [ketEntry (a,z) (b,z) (i,v) (j,w)]
    exact ite_eq_right (fun h => hz (congrArg Prod.snd h.1).symm)
  · simp

private theorem stationTensorRead_entry {α β : Type} [Fintype α] [Fintype β]
    (x y : (Register (α × β)).E) (a b : α) :
    ⟪x,(registerSplit (Equiv.refl (α × β))).left.pull (mu a b) y⟫_ℂ =
      ∑ z : β, conj ⟪ket (a,z),x⟫_ℂ * ⟪ket (b,z),y⟫_ℂ := by
  rw [stationTensorRead_units]
  simp only [sum_apply, inner_sum, mu, outer, InnerProductSpace.rankOne_apply,
    inner_smul_right, inner_conj_symm, mul_comm]

private theorem stationTensorRead_diagonal {α β : Type} [Fintype α] [Fintype β]
    (x y : (Register (α × β)).E) :
    (∑ a : α, ⟪x,(registerSplit (Equiv.refl (α × β))).left.pull (mu a a) y⟫_ℂ) =
      ⟪x,y⟫_ℂ := by
  rw [← inner_sum, ← sum_apply, ← map_sum, sum_mu_diagonal,
    (registerSplit (Equiv.refl (α × β))).left.total, one_apply_eq_self]

/-- The finite register with factorized columns is an isometric dilation and
its matrix-unit readings factor over the individual record registers. -/
theorem stationTensorRead {s : ℕ} {α ι : Type} [Fintype α] [Fintype ι]
    (e : ι ≃ (Fin s → α)) (n : Fin s → ℕ)
    (V : ∀ j, Iso (Register α) (Register (α × Fin (n j))))
    (T : Between (Register ι) (Register (ι × (∀ j, Fin (n j)))))
    (h : ∀ a b z, ⟪ket (b,z), T (ket a)⟫_ℂ =
      ∏ j, ⟪ket (e b j,z j), V j (ket (e a j))⟫_ℂ) :
    ∃ U : Iso (Register ι) (Register (ι × (∀ j, Fin (n j)))),
      U.toContinuousLinearMap = T ∧
      ∀ i h a b : ι, ⟪ket i, isometry U
        ((registerSplit (Equiv.refl (ι × (∀ j, Fin (n j))))).left.pull (mu a b)) (ket h)⟫_ℂ =
        ∏ j, ⟪ket (e i j), isometry (V j)
          ((registerSplit (Equiv.refl (α × Fin (n j)))).left.pull
            (mu (e a j) (e b j))) (ket (e h j))⟫_ℂ := by
  let Z := ∀ j, Fin (n j)
  let J := registerSplit (Equiv.refl (ι × Z))
  let F (j : Fin s) := registerSplit (Equiv.refl (α × Fin (n j)))
  have hRead (i k a b : ι) :
      ⟪T (ket i), J.left.pull (mu a b) (T (ket k))⟫_ℂ =
        ∏ j, ⟪V j (ket (e i j)), (F j).left.pull (mu (e a j) (e b j))
          (V j (ket (e k j)))⟫_ℂ := by
    let c (j : Fin s) (z : Fin (n j)) :=
      conj ⟪ket (e a j,z), V j (ket (e i j))⟫_ℂ *
        ⟪ket (e b j,z), V j (ket (e k j))⟫_ℂ
    calc
      _ = ∑ z : Z, ∏ j, c j (z j) := by
        rw [stationTensorRead_entry (α := ι) (β := Z) (T (ket i)) (T (ket k)) a b]
        apply Finset.sum_congr rfl
        intro z _
        rw [h i a z, h k b z, map_prod, ← Finset.prod_mul_distrib]
      _ = ∏ j, ∑ z : Fin (n j), c j z := (Fintype.prod_sum c).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        exact (stationTensorRead_entry (α := α) (β := Fin (n j))
          (V j (ket (e i j))) (V j (ket (e k j))) (e a j) (e b j)).symm
  have hGram (i k : ι) : ⟪T (ket i),T (ket k)⟫_ℂ = ⟪ket i,ket k⟫_ℂ := by
    calc
      _ = ∑ a, ⟪T (ket i), J.left.pull (mu a a) (T (ket k))⟫_ℂ :=
        (stationTensorRead_diagonal _ _).symm
      _ = ∑ a, ∏ j, ⟪V j (ket (e i j)), (F j).left.pull (mu (e a j) (e a j))
          (V j (ket (e k j)))⟫_ℂ := by simp only [hRead]
      _ = ∏ j, ∑ a : α, ⟪V j (ket (e i j)), (F j).left.pull (mu a a)
          (V j (ket (e k j)))⟫_ℂ := by
        rw [Fintype.prod_sum]
        exact Equiv.sum_comp e (fun a : Fin s → α => ∏ j,
          ⟪V j (ket (e i j)), (F j).left.pull (mu (a j) (a j)) (V j (ket (e k j)))⟫_ℂ)
      _ = ∏ j, ⟪V j (ket (e i j)), V j (ket (e k j))⟫_ℂ := by
        apply Finset.prod_congr rfl
        intro j _
        exact stationTensorRead_diagonal _ _
      _ = ∏ j, ⟪ket (e i j),ket (e k j)⟫_ℂ := by
        simp only [LinearIsometry.inner_map_map]
      _ = _ := by
        by_cases hik : i = k
        · subst k
          rw [ket_inner i i, ite_eq_left rfl]
          apply Finset.prod_eq_one
          intro j _
          rw [ket_inner (e i j) (e i j), ite_eq_left rfl]
        · have hDiff : ∃ j, e i j ≠ e k j := by
            by_contra! hSame
            exact hik (e.injective (funext hSame))
          obtain ⟨j,hj⟩ := hDiff
          rw [ket_inner i k, ite_eq_right hik]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ket_inner (e i j) (e k j), ite_eq_right hj])
  have hOrtho : Orthonormal ℂ (fun i : ι => T (ket i)) := by
    apply orthonormal_iff_ite.mpr
    intro i k
    rw [hGram, ket_inner i k]
  let basis := EuclideanSpace.basisFun ι ℂ
  let U : Iso (Register ι) (Register (ι × Z)) :=
    T.toLinearMap.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal hOrtho
  have hU : U.toContinuousLinearMap = T := rfl
  refine ⟨U,hU,?_⟩
  intro i k a b
  change ⟪ket i, sandwich U.toContinuousLinearMap (J.left.pull (mu a b)) (ket k)⟫_ℂ =
    ∏ j, ⟪ket (e i j), sandwich (V j).toContinuousLinearMap
      ((F j).left.pull (mu (e a j) (e b j))) (ket (e k j))⟫_ℂ
  rw [hU, sandwichEntry (H := Register ι) (K := Register (ι × Z))]
  refine (hRead i k a b).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  exact (sandwichEntry (V := (V j).toContinuousLinearMap)
    ((F j).left.pull (mu (e a j) (e b j))) (ket (e i j)) (ket (e k j))).symm

end QG.Scalar.Measurements.Stations
