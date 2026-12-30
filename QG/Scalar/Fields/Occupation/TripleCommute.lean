import QG.Scalar.Fields.Occupation.TripleFibre
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Canonical.BlackHoles.TripleGuard

/-! Conserved shell data and pointwise multiplication through the triple selector. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Canonical.BH (guardInsertThree_apply guardInsertThree_spectator guardInsertThree_third_sum)

variable {n : ℕ}

/-- The full momentum sum is preserved by an ordered triple replacement. -/
theorem guardInsertThree_sum (k : Shell n) (a : Fin 3 ↪ Fin n) (p : TripleFree) :
    (∑ i, Guard.insertThree k a (Guard.third (k ∘ a) p) i) = ∑ i, k i := by
  let selected := Finset.univ.map a
  have hpart (f : Shell n) : (∑ i, f i) = (∑ i, f (a i)) + ∑ i ∈ selectedᶜ, f i := by
    rw [← Finset.sum_map]
    exact (Finset.sum_add_sum_compl selected f).symm
  rw [hpart (Guard.insertThree k a (Guard.third (k ∘ a) p)), hpart k, guardInsertThree_third_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => guardInsertThree_spectator k a _ ?_
  intro hi'
  obtain ⟨j, rfl⟩ := hi'
  exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- A point of the fibre preserves every individual rounded leg energy. -/
theorem guardLeg_insertThree (c : Constants) (j : ℕ) (Q : Mat3) (k : Shell n)
    (a : Fin 3 ↪ Fin n) (p : TripleFree) (hp : p ∈ Guard.fibre c j Q (k ∘ a)) :
    (fun i => Guard.leg c (Guard.insertThree k a (Guard.third (k ∘ a) p) i)) =
      fun i => Guard.leg c (k i) := by
  funext i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨t, rfl⟩ := hi
    rw [guardInsertThree_apply]
    exact congrArg Prod.fst (hp.2 t)
  · rw [guardInsertThree_spectator k a _ hi]

theorem guardObservable_insertThree (c : Constants) (s : Schedule) (j : ℕ) (Q : Mat3)
    (k : Shell n) (a : Fin 3 ↪ Fin n) (p : TripleFree) (hp : p ∈ Guard.fibre c j Q (k ∘ a)) :
    (guardObservable c s).value n (Guard.insertThree k a (Guard.third (k ∘ a) p)) =
      (guardObservable c s).value n k := by
  let k' := Guard.insertThree k a (Guard.third (k ∘ a) p)
  have hleg (i : Fin n) : Guard.leg c (k' i) = Guard.leg c (k i) :=
    congrFun (guardLeg_insertThree c j Q k a p hp) i
  have hA : Guard.A c k' = Guard.A c k := by
    change (∑ i, Guard.leg c (k' i)) = ∑ i, Guard.leg c (k i)
    exact Finset.sum_congr rfl fun i _ => hleg i
  have hB : Guard.B c k' = Guard.B c k := by
    unfold Guard.B sumEnergy
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ => x ^ 2 / (1 + x)) (hleg i)
  have hSquare : Guard.square c s k' = Guard.square c s k := by
    unfold Guard.square
    apply tsum_congr
    intro b
    rw [hA]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun x : ℝ =>
      @ite ℝ (r b * x ∈ Set.Ioo (Real.log (r b))⁻¹ (Real.log (r b)))
        (Classical.propDecidable _) (x ^ 2) 0) (hleg i)
  change (Guard.A c k', Guard.B c k', c.length • (∑ i, k' i), Guard.square c s k') =
    (Guard.A c k, Guard.B c k, c.length • (∑ i, k i), Guard.square c s k)
  rw [hA, hB, show (∑ i, k' i) = ∑ i, k i from guardInsertThree_sum k a p, hSquare]

theorem number_insertThree (k : Shell n) (a : Fin 3 ↪ Fin n) (u : Shell 3) :
    ShellObservable.number.value n (Guard.insertThree k a u) = ShellObservable.number.value n k := rfl

/-- Any scalar function of the joint conserved data is constant on the fibre. -/
theorem guardJoint_insertThree (c : Constants) (s : Schedule)
    (f : GuardData → ℝ → (Fin n → ℝ) → Spins n → ℂ) (j : ℕ) (Q : Mat3)
    (k : Shell n) (a : Fin 3 ↪ Fin n) (p : TripleFree) (hp : p ∈ Guard.fibre c j Q (k ∘ a))
    (l : Spins n) :
    let m (t : Shell n) := f ((guardObservable c s).value n t) (ShellObservable.number.value n t)
      (fun i => Guard.leg c (t i)) l
    m (Guard.insertThree k a (Guard.third (k ∘ a) p)) = m k := by
  dsimp only
  rw [guardObservable_insertThree c s j Q k a p hp, number_insertThree,
    guardLeg_insertThree c j Q k a p hp]

/-- A multiplier constant on the fibre pulls out of the restricted Bochner integral. -/
theorem guardAverage_mul (c : Constants) (j : ℕ) (Q : Mat3) (m v : Sector n)
    (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n)
    (hm : ∀ p ∈ Guard.fibre c j Q (k ∘ a),
      m (Guard.insertThree k a (Guard.third (k ∘ a) p)) l = m k l) :
    Guard.average c j Q (fun t σ => m t σ * v t σ) a k l =
      m k l * Guard.average c j Q v a k l := by
  by_cases hactive : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
  · simp only [Guard.average, ite_eq_left hactive]
    have he := (ae_restrict_mem (μ := volume) (measurable_guardFibre c j Q (k ∘ a))).mono
      fun p hp => congrArg (· * v (Guard.insertThree k a (Guard.third (k ∘ a) p)) l) (hm p hp)
    rw [integral_congr_ae he, integral_const_mul, mul_div_assoc]
  · simp [Guard.average, hactive]

/-- A multiplier constant on each ordered fibre commutes pointwise with the full triple selector. -/
theorem guardTriples_mul (c : Constants) (μ : Measure Mat3) (j : ℕ) (m v : Sector n)
    (k : Shell n) (l : Spins n)
    (hm : ∀ (Q : Mat3) (a : Fin 3 ↪ Fin n) p, p ∈ Guard.fibre c j Q (k ∘ a) →
      m (Guard.insertThree k a (Guard.third (k ∘ a) p)) l = m k l) :
    Guard.triples c μ j (fun t σ => m t σ * v t σ) k l = m k l * Guard.triples c μ j v k l := by
  have h (Q : Mat3) (a : Fin 3 ↪ Fin n) := guardAverage_mul c j Q m v a k l (hm Q a)
  unfold Guard.triples
  simp_rw [h, ← mul_add, mul_div_assoc, integral_const_mul]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem guardJointAverage_mul (c : Constants) (s : Schedule)
    (f : GuardData → ℝ → (Fin n → ℝ) → Spins n → ℂ) (j : ℕ) (Q : Mat3)
    (v : Sector n) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    let m (t : Shell n) := f ((guardObservable c s).value n t) (ShellObservable.number.value n t)
      (fun i => Guard.leg c (t i))
    Guard.average c j Q (fun t σ => m t σ * v t σ) a k l =
      m k l * Guard.average c j Q v a k l :=
  guardAverage_mul c j Q _ v a k l fun p hp => guardJoint_insertThree c s f j Q k a p hp l

theorem guardJointTriples_mul (c : Constants) (s : Schedule)
    (f : GuardData → ℝ → (Fin n → ℝ) → Spins n → ℂ) (μ : Measure Mat3) (j : ℕ)
    (v : Sector n) (k : Shell n) (l : Spins n) :
    let m (t : Shell n) := f ((guardObservable c s).value n t) (ShellObservable.number.value n t)
      (fun i => Guard.leg c (t i))
    Guard.triples c μ j (fun t σ => m t σ * v t σ) k l =
      m k l * Guard.triples c μ j v k l :=
  guardTriples_mul c μ j _ v k l fun Q a p hp => guardJoint_insertThree c s f j Q k a p hp l

end QG.Scalar.Fields
