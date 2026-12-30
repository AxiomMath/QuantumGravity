import QG.Canonical.Scattering

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

/-- The original scalar-pair row with a single tensor has the same marked
entry in either prescription. -/
@[simp] theorem marked_scalar (A : CollisionData) (c : Constants) (full : Bool)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3) (u v : Axis)
    (hi : allScalar i) (hspin : j a = .inl (u, v)) (hother : ∀ b ≠ a, j b = sc) :
    marked A c full p q i j = (originalMark A c p q a u v : ℂ) := by
  rw [marked, Finset.sum_eq_single a]
  · rw [hspin]
    exact ite_eq_left (And.intro hi hother)
  · intro b _ hba
    simp only [hother b hba, sc]
  · simp

@[simp] theorem marked_allScalar_right (A : CollisionData) (c : Constants) (full : Bool)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (hj : allScalar j) :
    marked A c full p q i j = 0 := by
  rw [marked]
  exact Finset.sum_eq_zero fun a _ => by simp only [hj a, sc]

/-- The additional marked tree entries in the full prescription. -/
def markedCorrection (A : CollisionData) (c : Constants) : KernelRS 2 3 :=
  fun p q i j => ∑ a, match j a with
    | .inr _ => 0
    | .inl _ =>
      if allScalar i ∧ (∀ b ≠ a, j b = sc) then 0
      else markedWindow A c p q a * treeEntry c p q i j / Real.sqrt 12

theorem marked_difference (A : CollisionData) (c : Constants) :
    marked A c true - marked A c false = markedCorrection A c := by
  funext p q i j
  simp only [Pi.sub_apply, marked, markedCorrection, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hspin : j a with
  | inr u => simp
  | inl uv =>
    obtain ⟨u, v⟩ := uv
    by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · simp only [ite_eq_left h, sub_self]
    · simp only [ite_eq_right h, ite_true, Bool.false_eq_true, ite_false, sub_zero]

@[simp] theorem marked_difference_scalar (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3) (u v : Axis)
    (hi : allScalar i) (hspin : j a = .inl (u, v)) (hother : ∀ b ≠ a, j b = sc) :
    marked A c true p q i j - marked A c false p q i j = 0 := by
  rw [marked_scalar A c true p q i j a u v hi hspin hother,
    marked_scalar A c false p q i j a u v hi hspin hother, sub_self]

/-- The adjustment to the mixed-pair row. -/
def pairCorrection (A : CollisionData) (c : Constants) : KernelRS 2 2 :=
  fun p q i j =>
    if mixedPair i ∧ mixedPair j then
      let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
      treeEntry c p q i j / 2 * (A.adjust ξ * A.bump (pairCos p q i j) : ℝ)
    else 0

theorem pair_mixed_difference (A : CollisionData) (c : Constants) :
    pairKernel A c true - pairKernel A c false = pairCorrection A c := by
  funext p q i j
  by_cases hm : mixedPair i ∧ mixedPair j
  · have hs : ¬(allScalar i ∧ allScalar j) := by
      intro hs
      rcases hm.1 with h | h
      · exact h.2 (hs.1 1)
      · exact h.1 (hs.1 0)
    simp [pairKernel, pairCorrection, hm, hs, mul_add]
  · by_cases hs : allScalar i ∧ allScalar j <;> simp [pairKernel, pairCorrection, hm, hs]

@[simp] theorem pair_mixed_difference_of_mixed (A : CollisionData) (c : Constants)
    (p q : Shell 2) (i j : Spins 2) (hi : mixedPair i) (hj : mixedPair j) :
    pairKernel A c true p q i j - pairKernel A c false p q i j =
      treeEntry c p q i j / 2 *
        (A.adjust (c.G * invariantMass (total p) ^ 2 / c.hbar) * A.bump (pairCos p q i j) : ℝ) := by
  change (pairKernel A c true - pairKernel A c false) p q i j = _
  rw [pair_mixed_difference]
  simp [pairCorrection, hi, hj]

@[simp] theorem pair_mixed_difference_of_not_mixed (A : CollisionData) (c : Constants)
    (p q : Shell 2) (i j : Spins 2) (h : ¬(mixedPair i ∧ mixedPair j)) :
    pairKernel A c true p q i j - pairKernel A c false p q i j = 0 := by
  change (pairKernel A c true - pairKernel A c false) p q i j = _
  rw [pair_mixed_difference]
  simp [pairCorrection, h]

theorem marked_false (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    marked A c false p q i j = ∑ a, match j a with
      | .inr _ => 0
      | .inl (u, v) =>
        if allScalar i ∧ (∀ b ≠ a, j b = sc) then (originalMark A c p q a u v : ℂ) else 0 := by
  simp only [marked, Bool.false_eq_true, ite_false]
  exact Finset.sum_congr rfl fun a _ => by cases j a <;> rfl

/-- The pair prescription consists of the unadjusted pair kernel and the
original mark with its adjoint. -/
theorem prescribed_false (A : CollisionData) (c : Constants) :
    prescribedBlock A c false =
      fun r s =>
        match (motive := ∀ r s : ℕ, KernelRS r s) r, s with
        | 2, 2 => pairKernel A c false
        | 2, 3 => marked A c false
        | 3, 2 => fun p q i j => conj (marked A c false q p j i)
        | _, _ => 0 := by
  funext r s
  split <;> simp [prescribedBlock, *]

/-- The signed difference at each incoming and outgoing arity. -/
theorem prescribed_difference (A : CollisionData) (c : Constants) :
    (fun r s => prescribedBlock A c true r s - prescribedBlock A c false r s) =
      fun r s =>
        match (motive := ∀ r s : ℕ, KernelRS r s) r, s with
        | 2, 2 => pairCorrection A c
        | 2, 3 => markedCorrection A c + ordinaryBlock A c
        | 3, 2 => fun p q i j => conj (markedCorrection A c q p j i) + ordinaryBlock A c p q i j
        | _, _ => ordinaryBlock A c := by
  funext r s
  split
  · exact pair_mixed_difference A c
  · simp only [prescribedBlock, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [add_sub_right_comm, marked_difference]
  · funext p q i j
    simp only [prescribedBlock, ite_true, Bool.false_eq_true, ite_false, add_zero,
      Pi.sub_apply]
    rw [add_sub_right_comm, ← map_sub]
    change conj ((marked A c true - marked A c false) q p j i) + ordinaryBlock A c p q i j = _
    rw [marked_difference]
  · simp [prescribedBlock, *]

end QG.Scalar.Scattering
