import QG.Scalar.Fields.Occupation.TripleSymmetry
import QG.Scalar.Fields.Occupation.TripleCommute
import QG.Scalar.Fields.Occupation.Frames

/-! Pointwise properties of the weighted Haar triple series. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel BH Boson

variable {n : ℕ}

def weightedTriples (c : Constants) (s : Schedule) (w : ℝ → ℝ) {n : ℕ} (v : Sector n) : Sector n :=
  fun k l => ∑' j, ((w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) *
    Guard.triples c frameMeasure j v k l

private theorem schedule_chi_tail (s : Schedule) (t : ℝ) :
    ∃ N : ℕ, ∀ j ≥ N, s.χ j t = 0 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hr (2 * t + 1))
  refine ⟨N, fun j hj => ?_⟩
  by_contra hne
  have hx := (s.support j).2.1 (subset_closure (show t ∈ Function.support (s.χ j) from hne))
  have hlo : r j / 2 ≤ t := hx.1
  linarith [hN j hj]

private theorem weightedTerm_eq_zero {c : Constants} {s : Schedule} (w : ℝ → ℝ)
    (v : Sector n) {k : Shell n} (l : Spins n) {j : ℕ} (hj : s.χ j (Guard.A c k) = 0) :
    ((w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) *
      Guard.triples c frameMeasure j v k l = 0 := by
  simp [hj]

/-- At any shell point, the series is the sum of a finite initial segment. -/
theorem weightedTriples_hasSum (c : Constants) (s : Schedule) (w : ℝ → ℝ) (v : Sector n)
    (k : Shell n) (l : Spins n) :
    HasSum (fun j => ((w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) *
      Guard.triples c frameMeasure j v k l) (weightedTriples c s w v k l) := by
  obtain ⟨N, hN⟩ := schedule_chi_tail s (Guard.A c k)
  have hz (j : ℕ) (hj : j ∉ Finset.range N) :
      ((w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) *
        Guard.triples c frameMeasure j v k l = 0 :=
    weightedTerm_eq_zero w v l (hN j (Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h)))
  unfold weightedTriples
  rw [tsum_eq_sum (s := Finset.range N) hz]
  exact hasSum_sum_of_ne_finset_zero hz

private theorem screen_sum {ι : Type*} {k : Space3} (s : Finset ι) (f : ι → Fibre)
    (hf : ∀ i ∈ s, Screen k (f i)) : Screen k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using screen_zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact screen_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem weightedTriples_perm_ae (c : Constants) (s : Schedule) (w : ℝ → ℝ) {v : Sector n}
    (hv : SymmetricSector v) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l,
      weightedTriples c s w v (k ∘ σ) (l ∘ σ) = weightedTriples c s w v k l := by
  have hp := ae_all_iff.mpr (fun j => guardTriples_perm_ae c frameMeasure j hv σ)
  filter_upwards [hp] with k hk l
  have hA := (roundedObservable c).perm n σ k
  change Guard.A c (k ∘ σ) = Guard.A c k at hA
  simp only [weightedTriples, hA, hk]

theorem weightedTriples_screen_ae (c : Constants) (s : Schedule) (w : ℝ → ℝ) {v : Sector n}
    (hv : SymmetricSector v) : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l b,
      Screen (k b) (fun z => weightedTriples c s w v k (Function.update l b z)) := by
  let : IsProbabilityMeasure frameMeasure := frameMeasure_frames.1
  have hs := ae_all_iff.mpr fun j => guardTriples_screen_ae c frameMeasure j hv
  filter_upwards [hs] with k hk l b
  obtain ⟨N, hN⟩ := schedule_chi_tail s (Guard.A c k)
  let f (j : ℕ) (z : Component) := ((w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ) : ℂ) *
    Guard.triples c frameMeasure j v k (Function.update l b z)
  have hsum : (fun z => weightedTriples c s w v k (Function.update l b z)) =
      ∑ j ∈ Finset.range N, f j := by
    funext z
    rw [Finset.sum_apply]
    exact tsum_eq_sum fun j hj => weightedTerm_eq_zero w v _
      (hN j (Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h)))
  rw [hsum]
  exact screen_sum _ f fun j _ => screen_smul _ (hk j l b)

theorem weightedTriples_symmetry (c : Constants) (s : Schedule) (w : ℝ → ℝ) {v : Sector n}
    (hv : SymmetricSector v) :
    (∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l,
      weightedTriples c s w v (k ∘ σ) (l ∘ σ) = weightedTriples c s w v k l) ∧
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l b,
      Screen (k b) (fun z => weightedTriples c s w v k (Function.update l b z)) :=
  ⟨weightedTriples_perm_ae c s w hv, weightedTriples_screen_ae c s w hv⟩

theorem weightedTriples_joint_mul (c : Constants) (s : Schedule) (w : ℝ → ℝ)
    (f : GuardData → ℝ → (Fin n → ℝ) → Spins n → ℂ) (v : Sector n) (k : Shell n) (l : Spins n) :
    let m (t : Shell n) := f ((guardObservable c s).value n t) (ShellObservable.number.value n t)
      (fun i => Guard.leg c (t i))
    weightedTriples c s w (fun t σ => m t σ * v t σ) k l =
      m k l * weightedTriples c s w v k l := by
  let m (t : Shell n) := f ((guardObservable c s).value n t) (ShellObservable.number.value n t)
    (fun i => Guard.leg c (t i))
  change weightedTriples c s w (fun t σ => m t σ * v t σ) k l = m k l * weightedTriples c s w v k l
  let d (j : ℕ) : ℂ := (w (Guard.A c k) * s.χ j (Guard.A c k)^2 : ℝ)
  have h (j : ℕ) : Guard.triples c frameMeasure j (fun t σ => m t σ * v t σ) k l =
      m k l * Guard.triples c frameMeasure j v k l := guardJointTriples_mul c s f frameMeasure j v k l
  calc
    _ = ∑' j, m k l * (d j * Guard.triples c frameMeasure j v k l) := by
      apply tsum_congr
      intro j
      change d j * Guard.triples c frameMeasure j (fun t σ => m t σ * v t σ) k l = _
      rw [h, mul_left_comm]
    _ = _ := tsum_mul_left

theorem guardTriples_congr_ae (c : Constants) (μ : Measure Mat3) (j : ℕ) {v u : Sector n}
    (h : v =ᵐ[volume] u) : Guard.triples c μ j v =ᵐ[volume] Guard.triples c μ j u := by
  have ha : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ (a : Fin 3 ↪ Fin n) (l : Spins n) (Q : Mat3),
      Guard.average c j Q v a k l = Guard.average c j Q u a k l :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun l =>
      guardAverage_congr_ae c j a l (h.mono fun _ hk => congrFun hk l)
  filter_upwards [ha] with k hk
  funext l
  simp only [Guard.triples, hk]

theorem weightedTriples_congr_ae (c : Constants) (s : Schedule) (w : ℝ → ℝ) {v u : Sector n}
    (h : v =ᵐ[volume] u) : weightedTriples c s w v =ᵐ[volume] weightedTriples c s w u := by
  have ha := ae_all_iff.mpr fun j => guardTriples_congr_ae c frameMeasure j h
  filter_upwards [ha] with k hk
  funext l
  apply tsum_congr
  intro j
  exact congrArg (_ * ·) (congrFun (hk j) l)

@[simp] theorem weightedTriples_zero (c : Constants) (s : Schedule) (w : ℝ → ℝ) :
    weightedTriples c s w (0 : Sector n) = 0 := by
  funext k l
  simp [weightedTriples, Guard.triples, Guard.average]

end QG.Scalar.Fields
