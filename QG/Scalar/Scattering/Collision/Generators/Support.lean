import QG.Scalar.Scattering.Collision.Generators.Ordinary

/-! From window separation to the kernel-level exclusion in `Ceilings`. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem originalMark_zero (A : CollisionData) (c : Constants) (k : Shell 2) (l : Shell 3)
    (a : Fin 3) (i j : Axis) (h : originalWindow A c k l a = 0) :
    originalMark A c k l a i j = 0 := by
  unfold originalWindow at h
  unfold originalMark
  dsimp only at h ⊢
  rcases mul_eq_zero.mp h with h | h <;> simp only [h, zero_mul, mul_zero, zero_div]

theorem marked_zero (A : CollisionData) (c : Constants) (full : Bool)
    (k : Shell 2) (l : Shell 3) (i : Spins 2) (j : Spins 3)
    (h : ∀ a, originalWindow A c k l a = 0 ∧ markedWindow A c k l a = 0) :
    marked A c full k l i j = 0 := by
  unfold marked
  apply Finset.sum_eq_zero
  intro a _
  cases hj : j a with
  | inr => rfl
  | inl x =>
    obtain ⟨b,d⟩ := x
    simp [originalMark_zero A c k l a b d (h a).1, (h a).2]

theorem marked_exclusion (A : CollisionData) (c : Constants)
    (sep : WindowSeparation A c) (k : Shell 2) (l : Shell 3) (i : Spins 2) (j : Spins 3)
    (hk : total k = total l) (hm : marked A c true k l i j ≠ 0) :
    ordinaryWindow A c k l = 0 := by
  rcases (Real.sqrt_nonneg (-minkowski (total k) (total k))).eq_or_lt with h | h
  · exact ordinary_zero_mass A c k l h.symm _ (outgoing_internal 0 1 (by decide))
  let u : FiveShell := ⟨(k,l), hk, h⟩
  by_contra hn
  have ho : u ∈ tsupport (fun v : FiveShell => ordinaryWindow A c v.val.1 v.val.2) :=
    subset_closure hn
  apply hm
  apply marked_zero
  intro a
  have avoid : u ∉ marks A c a := fun hu => Set.disjoint_left.mp (sep.1 a) hu ho
  constructor
  · by_contra h₀
    exact avoid (Or.inl (subset_closure h₀))
  · by_contra h₁
    exact avoid (Or.inr (subset_closure h₁))

end QG.Scalar.Scattering
