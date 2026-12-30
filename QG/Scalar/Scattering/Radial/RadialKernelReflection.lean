import QG.Scalar.Scattering.Radial.RadialKernelReflectionKinematics

/-! Scalar sign and spatial reversal of the prescribed collision kernels
and of each active angular band. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Binding.RowSign (weight)
open QG.Canonical.ActiveBands
open private marked_split from QG.Canonical.ActiveBands

/-- Pointwise invariance under scalar sign and simultaneous spatial reversal
with conjugation. -/
def RadialReflections {r s : ℕ} (K : KernelRS r s) : Prop :=
  ∀ p q i j, (weight i * weight j) * K p q i j = K p q i j ∧
    K (-p) (-q) i j = conj (K p q i j)

private theorem reflections_zero (r s : ℕ) : RadialReflections (0 : KernelRS r s) := by
  intro p q i j
  simp

private theorem reflections_add {r s : ℕ} {K L : KernelRS r s}
    (hK : RadialReflections K) (hL : RadialReflections L) : RadialReflections (K + L) := by
  intro p q i j
  simp only [Pi.add_apply, mul_add, map_add, (hK p q i j).1, (hK p q i j).2,
    (hL p q i j).1, (hL p q i j).2, and_self]

private theorem reflections_transpose {r s : ℕ} {K : KernelRS r s}
    (h : RadialReflections K) :
    RadialReflections (fun q p j i => conj (K p q i j) : KernelRS s r) := by
  intro q p j i
  refine ⟨?_, congrArg conj (h p q i j).2⟩
  simpa only [map_mul, radialWeight_conj, mul_comm (weight i) (weight j)] using
    congrArg conj (h p q i j).1

private theorem reflections_sum {r s : ℕ} {ι : Type} [Fintype ι] {K : ι → KernelRS r s}
    (h : ∀ a, RadialReflections (K a)) :
    RadialReflections (fun p q i j => ∑ a, K a p q i j) := by
  intro p q i j
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (h a p q i j).1
  · rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (h a p q i j).2

private theorem reflections_real_mul {r s : ℕ} {K : KernelRS r s}
    (h : RadialReflections K) (f : Shell r → Shell s → Spins r → Spins s → ℝ)
    (hf : ∀ p q i j, f (-p) (-q) i j = f p q i j) :
    RadialReflections (fun p q i j => (f p q i j : ℂ) * K p q i j) := by
  intro p q i j
  constructor
  · rw [mul_left_comm, (h p q i j).1]
  · change (f (-p) (-q) i j : ℂ) * K (-p) (-q) i j =
      conj ((f p q i j : ℂ) * K p q i j)
    rw [hf, (h p q i j).2, map_mul, Complex.conj_ofReal]

private theorem allScalar_weight (i : Spins 2) (hi : allScalar i) : weight i = 1 := by
  norm_num [weight, Fin.prod_univ_two, hi 0, hi 1]

private theorem twoScalars_weight (j : Spins 3) (a : Fin 3) (u v : Axis)
    (ha : j a = .inl (u,v)) (hj : ∀ b, b ≠ a → j b = sc) : weight j = 1 := by
  rw [weight, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  have hprod : (∏ b ∈ Finset.univ.erase a, if j b = sc then (-1 : ℂ) else 1) =
      ∏ _ ∈ Finset.univ.erase a, (-1 : ℂ) := by
    apply Finset.prod_congr rfl
    intro b hb
    rw [hj b (Finset.ne_of_mem_erase hb)]
    simp
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a)]
  norm_num [ha, sc]

theorem pairKernel_reflections (A : CollisionData) (c : Constants) (full : Bool) :
    RadialReflections (pairKernel A c full) := by
  intro p q i j
  unfold pairKernel
  simp only [radialMass_neg, radialPairCos_neg]
  by_cases hs : allScalar i ∧ allScalar j
  · simp only [ite_eq_left hs, allScalar_weight i hs.1, allScalar_weight j hs.2, one_mul,
      Complex.conj_ofReal, and_self]
  · simp only [ite_eq_right hs]
    constructor
    · rw [← mul_assoc, ← mul_div_assoc, radialTree_sign]
    · simp only [radialTree_reverse, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal]

private theorem ordinary_reflections (A : CollisionData) (c : Constants) (r s : ℕ) :
    RadialReflections (ordinaryBlock A c : KernelRS r s) := by
  intro p q i j
  unfold ordinaryBlock
  constructor
  · rw [← mul_div_assoc, mul_left_comm, radialTree_sign]
  · simp only [radialOrdinaryWindow_neg, radialTree_reverse, map_div₀, map_mul, Complex.conj_ofReal]

private theorem markEntry_reflections (A : CollisionData) (c : Constants) (original : Bool)
    (a : Fin 3) : RadialReflections (fun p q i j => markEntry A c original p q i j a) := by
  intro p q i j
  unfold markEntry
  cases ha : j a with
  | inr b => simp [ha]
  | inl uv =>
    rcases uv with ⟨u,v⟩
    simp only [ha]
    by_cases hs : allScalar i ∧ (∀ b, b ≠ a → j b = sc)
    · simp only [ite_eq_left hs]
      cases original <;> simp [allScalar_weight i hs.1,
        twoScalars_weight j a u v ha hs.2, radialOriginalMark_neg]
    · cases original
      · simp only [ite_eq_right hs, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rw [← mul_div_assoc, mul_left_comm, radialTree_sign]
        · simp only [radialMarkedWindow_neg, radialTree_reverse, map_div₀, map_mul,
            Complex.conj_ofReal]
      · simp [hs]

private theorem weightedMark_reflections (A : CollisionData) (c : Constants) (original : Bool)
    (w : ℝ → ℝ) :
    RadialReflections (weightedMark A c original w) :=
  reflections_sum fun a =>
    reflections_real_mul (markEntry_reflections A c original a)
      (fun p q _ _ => w (markDistance original p q a))
      (fun p q _ _ => congrArg w (radialMarkDistance_neg original p q a))

private theorem marked_reflections (A : CollisionData) (c : Constants) (full : Bool) :
    RadialReflections (marked A c full) := by
  cases full
  · have h : marked A c false = weightedMark A c true (fun _ => 1) := by
      funext p q i j
      unfold marked weightedMark
      simp only [Complex.ofReal_one, one_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold markEntry
      rcases j a with b | b
      · rcases b with ⟨u,v⟩
        simp
      · rfl
    rw [h]
    exact weightedMark_reflections A c true _
  · have h : marked A c true =
        weightedMark A c true (fun _ => 1) + weightedMark A c false (fun _ => 1) :=
      funext fun p => funext fun q => funext fun i => funext fun j => (marked_split A c p q i j).symm
    rw [h]
    exact reflections_add (weightedMark_reflections A c true _) (weightedMark_reflections A c false _)

theorem prescribedBlock_reflections (A : CollisionData) (c : Constants) (full : Bool) (r s : ℕ) :
    RadialReflections (prescribedBlock A c full r s) := by
  have hOrd (r s : ℕ) :
      RadialReflections (if full then ordinaryBlock A c else (0 : KernelRS r s)) := by
    cases full
    · exact reflections_zero r s
    · exact ordinary_reflections A c r s
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first
    | exact hOrd _ _
    | exact pairKernel_reflections A c full
    | exact reflections_add (marked_reflections A c full) (hOrd 2 3)
    | have hPoint : RadialReflections
          (fun p q i j => if full then ordinaryBlock A c p q i j else 0 : KernelRS 3 2) := by
        cases full
        · exact reflections_zero 3 2
        · exact ordinary_reflections A c 3 2
      exact reflections_add (reflections_transpose (marked_reflections A c full)) hPoint

private theorem originalLaw_reflections (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) (r s : ℕ) : RadialReflections (originalLaw A c w r s) := by
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first
    | exact reflections_zero _ _
    | exact reflections_real_mul (pairKernel_reflections A c true)
        (fun p q i j => w (pairDistance p q i j))
        (by intro p q i j; simp only [pairDistance, radialPairCos_neg])
    | exact weightedMark_reflections A c true w
    | exact reflections_transpose (weightedMark_reflections A c true w)

private theorem otherLaw_reflections (A : CollisionData) (c : Constants)
    (w : ℝ → ℝ) (r s : ℕ) : RadialReflections (otherLaw A c w r s) := by
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals first
    | exact reflections_zero _ _
    | exact weightedMark_reflections A c false w
    | exact reflections_transpose (weightedMark_reflections A c false w)

theorem activeBlock_reflections (d : Data) (A : CollisionData) (c : Constants) (j r s : ℕ) :
    RadialReflections (QG.Canonical.ActiveBands.block d A c j r s) := by
  cases j with
  | zero =>
    intro p q i j
    by_cases h : 5 ≤ r+s
    · simpa only [QG.Canonical.ActiveBands.block, ordinary, ite_eq_left h] using
        ordinary_reflections A c r s p q i j
    · simp [QG.Canonical.ActiveBands.block, ordinary, h]
  | succ j =>
    change RadialReflections
      ((if j % 2 = 0 then originalLaw A c (d.angular (j/2))
        else otherLaw A c (d.angular (j/2))) r s)
    split
    · exact originalLaw_reflections A c _ r s
    · exact otherLaw_reflections A c _ r s

end QG.Scalar.Scattering
