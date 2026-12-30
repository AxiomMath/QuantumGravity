import QG.Scalar.Measurements.Laboratory.ElementaryCut

/-! The action of an involution swapping finitely supported projection
components with their disjoint images. -/

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

set_option autoImplicit false

theorem finite_swap {H : Hilbert} (P : ℕ → Op H) (U : Unitary H H)
    (hU : ∀ v, U (U v) = v)
    (hP : ∀ j, P j * P j = P j)
    (hApart : ∀ j k, j ≠ k → P j * P k = 0)
    (hImage : ∀ j k v, P j (U (P k v)) = 0)
    (hFix : ∀ v, (∀ j, P j v = 0) → (∀ j, P j (U v) = 0) → U v = v)
    (v : H.E) (F : Finset ℕ) (hz : ∀ j ∉ F, P j v = 0 ∧ P j (U v) = 0) :
    U v = v + ∑ j ∈ F, (U (P j v) + P j (U v) - (P j v + U (P j (U v)))) := by
  have hCross {i j : ℕ} (hij : i ≠ j) (w : H.E) : P i (P j w) = 0 := by
    change (P i * P j) w = 0
    rw [hApart i j hij, zero_apply]
  have hSum (w : H.E) (hw : ∀ i ∉ F, P i w = 0) (i : ℕ) :
      (∑ j ∈ F, P i (P j w)) = P i w := by
    by_cases hi : i ∈ F
    · rw [Finset.sum_eq_single_of_mem i hi]
      · exact DFunLike.congr_fun (hP i) w
      · intro j _ hj
        exact hCross hj.symm w
    · rw [hw i hi]
      apply Finset.sum_eq_zero
      intro j hj
      apply hCross
      intro hij
      subst j
      exact hi hj
  let a (j : ℕ) := P j v + U (P j (U v))
  have ha (j : ℕ) : U (a j) = U (P j v) + P j (U v) := by
    simp only [a, map_add, hU]
  have hv (i : ℕ) : P i (v - ∑ j ∈ F, a j) = 0 := by
    simp only [map_sub, map_sum, a, map_add, hImage, add_zero]
    rw [hSum v (fun j hj => (hz j hj).1) i, sub_self]
  have huv (i : ℕ) : P i (U (v - ∑ j ∈ F, a j)) = 0 := by
    simp only [map_sub, map_sum, ha, map_add, hImage, zero_add]
    rw [hSum (U v) (fun j hj => (hz j hj).2) i, sub_self]
  have hFixed := hFix (v - ∑ j ∈ F, a j) hv huv
  rw [map_sub, map_sum] at hFixed
  calc
    U v = (U v - ∑ j ∈ F, U (a j)) + ∑ j ∈ F, U (a j) := by abel
    _ = (v - ∑ j ∈ F, a j) + ∑ j ∈ F, U (a j) := by rw [hFixed]
    _ = v + ∑ j ∈ F, (U (P j v) + P j (U v) - a j) := by
      rw [Finset.sum_sub_distrib]
      simp only [ha]
      abel

end QG.Scalar.Measurements.Laboratory
