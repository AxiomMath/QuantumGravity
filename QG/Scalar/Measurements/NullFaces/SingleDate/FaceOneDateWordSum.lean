import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateNumberMarkedWords

/-! Finite sums over distinct removal positions, with a fixed weight on each position. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Laboratory

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Sum over assignments to the indicated positions, carrying the weight
of each position along with it. The other coordinates are held fixed. -/
def oneDateWordSum (W : ι → κ → ℝ≥0∞) :
    List ι → (ι → κ) → ((ι → κ) → ℝ≥0∞) → ℝ≥0∞
  | [], a, f => f a
  | i :: is, a, f => ∑ k, W i k * oneDateWordSum W is (Function.update a i k) f

/-- The function depends only on the indicated positions. -/
def OneDateDependsOn (is : List ι) (f : (ι → κ) → ℝ≥0∞) : Prop :=
  ∀ a b, (∀ i ∈ is, a i = b i) → f a = f b

theorem oneDateWordSum_mono (W : ι → κ → ℝ≥0∞) (is : List ι) (a : ι → κ)
    {f g : (ι → κ) → ℝ≥0∞} (h : ∀ b, f b ≤ g b) :
    oneDateWordSum W is a f ≤ oneDateWordSum W is a g := by
  induction is generalizing a with
  | nil => exact h a
  | cons i is ih =>
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul' le_rfl (ih _)

theorem oneDateWordSum_weight_mono {W V : ι → κ → ℝ≥0∞} (is : List ι) (a : ι → κ)
    (f : (ι → κ) → ℝ≥0∞) (h : ∀ i k, W i k ≤ V i k) :
    oneDateWordSum W is a f ≤ oneDateWordSum V is a f := by
  induction is generalizing a with
  | nil => exact le_rfl
  | cons i is ih =>
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul' (h i k) (ih _)

theorem oneDateWordSum_add (W : ι → κ → ℝ≥0∞) (is : List ι) (a : ι → κ)
    (f g : (ι → κ) → ℝ≥0∞) :
    oneDateWordSum W is a (fun b => f b + g b) =
      oneDateWordSum W is a f + oneDateWordSum W is a g := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => simp only [oneDateWordSum, ih, mul_add, Finset.sum_add_distrib]

private theorem sumZero (W : ι → κ → ℝ≥0∞) (is : List ι) (a : ι → κ) :
    oneDateWordSum W is a (fun _ => 0) = 0 := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => simp [oneDateWordSum, ih]

theorem oneDateWordSum_listSum {β : Type*} (W : ι → κ → ℝ≥0∞)
    (is : List ι) (a : ι → κ) (xs : List β) (f : β → (ι → κ) → ℝ≥0∞) :
    oneDateWordSum W is a (fun b => (xs.map (fun x => f x b)).sum) =
      (xs.map (fun x => oneDateWordSum W is a (f x))).sum := by
  induction xs with
  | nil => exact sumZero W is a
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, oneDateWordSum_add, ih]

theorem oneDateWordSum_congr (W : ι → κ → ℝ≥0∞) (is : List ι) (a : ι → κ)
    (f g : (ι → κ) → ℝ≥0∞) (h : ∀ b, (∀ i ∉ is, a i = b i) → f b = g b) :
    oneDateWordSum W is a f = oneDateWordSum W is a g := by
  induction is generalizing a with
  | nil => exact h a (fun _ _ => rfl)
  | cons i is ih =>
    simp only [oneDateWordSum]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply ih
    intro b hb
    apply h b
    intro j hj
    simp only [List.mem_cons, not_or] at hj
    exact (Function.update_of_ne hj.1 k a).symm.trans (hb j hj.2)

private theorem sumPairCongr (W : ι → κ → ℝ≥0∞) (is : List ι) (a b : ι → κ)
    (f g : (ι → κ) → ℝ≥0∞)
    (h : ∀ u v, (∀ i ∈ is, u i = v i) → (∀ i ∉ is, a i = u i) →
      (∀ i ∉ is, b i = v i) → f u = g v) :
    oneDateWordSum W is a f = oneDateWordSum W is b g := by
  induction is generalizing a b with
  | nil => exact h a b (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
  | cons i is ih =>
    simp only [oneDateWordSum]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply ih
    intro u v huv hu hv
    apply h u v
    · intro j hj
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        by_cases hi : i ∈ is
        · exact huv i hi
        · exact (hu i hi).symm.trans ((by simp : Function.update a i k i =
            Function.update b i k i).trans (hv i hi))
      · exact huv j hj
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      exact (Function.update_of_ne hj.1 k a).symm.trans (hu j hj.2)
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      exact (Function.update_of_ne hj.1 k b).symm.trans (hv j hj.2)

theorem oneDateWordSum_independent (W : ι → κ → ℝ≥0∞) (is : List ι) (a b : ι → κ)
    (f : (ι → κ) → ℝ≥0∞) (hf : OneDateDependsOn is f) :
    oneDateWordSum W is a f = oneDateWordSum W is b f :=
  sumPairCongr W is a b f f (fun u v h _ _ => hf u v h)

theorem oneDateWordSum_mul (W : ι → κ → ℝ≥0∞) (is : List ι) (a : ι → κ)
    (c : ℝ≥0∞) (f : (ι → κ) → ℝ≥0∞) :
    oneDateWordSum W is a (fun b => c * f b) = c * oneDateWordSum W is a f := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [oneDateWordSum, ih, Finset.mul_sum, mul_left_comm]

private theorem sumAppend (W : ι → κ → ℝ≥0∞) (is js : List ι) (a : ι → κ)
    (f : (ι → κ) → ℝ≥0∞) :
    oneDateWordSum W (is ++ js) a f = oneDateWordSum W is a (fun b => oneDateWordSum W js b f) := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, oneDateWordSum, ih]

/-- Independent groups of positions have a product of squared-sum prices. -/
theorem oneDateWordSum_split (W : ι → κ → ℝ≥0∞) (is js : List ι) (a : ι → κ)
    (f g : (ι → κ) → ℝ≥0∞) (hd : List.Disjoint is js)
    (hf : OneDateDependsOn is f) (hg : OneDateDependsOn js g) :
    oneDateWordSum W (is ++ js) a (fun b => f b * g b) =
      oneDateWordSum W is a f * oneDateWordSum W js a g := by
  rw [sumAppend, mul_comm, ← oneDateWordSum_mul]
  apply oneDateWordSum_congr
  intro b _
  have h := oneDateWordSum_congr W js b (fun c => f c * g c) (fun c => f b * g c) (fun c hc => by
    rw [hf c b (fun i hi => (hc i (fun hj => hd hi hj)).symm)])
  rw [h, oneDateWordSum_mul, oneDateWordSum_independent W js b a g hg, mul_comm]

/-- The result is unchanged by reordering a list of distinct positions. -/
theorem oneDateWordSum_perm (W : ι → κ → ℝ≥0∞) {is js : List ι}
    (hp : is.Perm js) (hn : is.Nodup) (a : ι → κ) (f : (ι → κ) → ℝ≥0∞) :
    oneDateWordSum W is a f = oneDateWordSum W js a f := by
  induction hp generalizing a with
  | nil => rfl
  | cons i h ih =>
    simp only [oneDateWordSum, ih (List.nodup_cons.mp hn).2]
  | swap i j l =>
    have hij : i ≠ j := by
      intro h
      subst j
      exact (List.nodup_cons.mp hn).1 (List.mem_cons_self)
    simp only [oneDateWordSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_assoc, ← mul_assoc, mul_comm (W j m) (W i k), Function.update_comm hij.symm]
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hn a).trans (ih₂ (h₁.nodup_iff.mp hn) a)

end QG.Scalar.Laboratory
