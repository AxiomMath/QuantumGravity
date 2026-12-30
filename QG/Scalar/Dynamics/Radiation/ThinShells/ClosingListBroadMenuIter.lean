import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

/-! Totally bounded menus for any fixed number of label transformations. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- A cofinal scale absorbs every fixed iteration depth into a single family
of totally bounded menus. The admissible sequences are closed under cofinal
reindexing and under a binary step controlled by the same set for both inputs. -/
theorem broad_menu_iter {α : Type} [PseudoMetricSpace α]
    (B : ℕ → Set α) (hB : ∀ n, TotallyBounded (B n))
    (F : ℕ → Set α → Set α) (hF : ∀ n C, TotallyBounded C → TotallyBounded (F n C)) :
    ∃ (A : ℕ → Set α) (P : (ℕ → ℝ) → (ℕ → α) → Prop),
      (∀ n, TotallyBounded (A n)) ∧
      (∀ {L x}, Tendsto L atTop atTop → (∀ᶠ i in atTop, x i ∈ B ⌈L i⌉₊) → P L x) ∧
      (∀ {L x}, P L x → ∀ᶠ i in atTop, x i ∈ A ⌈L i⌉₊) ∧
      (∀ {L x φ}, P L x → Tendsto φ atTop atTop → P (L ∘ φ) (x ∘ φ)) ∧
      (∀ {L x y z}, P L x → P L y →
        (∀ᶠ i in atTop, ∀ C : Set α, x i ∈ C → y i ∈ C → z i ∈ F ⌈L i⌉₊ C) → P L z) := by
  let H (n k : ℕ) : Set α := Nat.rec (B n) (fun _ C => C ∪ F n C) k
  have hTotal (n k : ℕ) : TotallyBounded (H n k) := by
    induction k with
    | zero => exact hB n
    | succ k hk =>
      change TotallyBounded (H n k ∪ F n (H n k))
      exact hk.union (hF _ _ hk)
  have hMono (n : ℕ) : Monotone (H n) := monotone_nat_of_le_succ fun k => by
    change H n k ⊆ H n k ∪ F n (H n k)
    exact subset_union_left
  let P (L : ℕ → ℝ) (x : ℕ → α) : Prop :=
    Tendsto L atTop atTop ∧ ∃ k, ∀ᶠ i in atTop, x i ∈ H ⌈L i⌉₊ k
  refine ⟨fun n => H n n, P, fun n => hTotal n n, ?_, ?_, ?_, ?_⟩
  · intro L x hL hx
    exact ⟨hL, 0, hx⟩
  · intro L x hx
    obtain ⟨hL, k, hk⟩ := hx
    filter_upwards [hk, hL.eventually_ge_atTop (k:ℝ)] with i hxi hi
    have hIndex : k ≤ ⌈L i⌉₊ := Nat.cast_le.mp (hi.trans (Nat.le_ceil (L i)))
    exact hMono ⌈L i⌉₊ hIndex hxi
  · intro L x φ hx hφ
    obtain ⟨hL, k, hk⟩ := hx
    exact ⟨hL.comp hφ, k, hφ.eventually hk⟩
  · intro L x y z hx hy hz
    obtain ⟨hL, k, hk⟩ := hx
    obtain ⟨_, q, hq⟩ := hy
    refine ⟨hL, max k q + 1, ?_⟩
    filter_upwards [hk, hq, hz] with i hxi hyi hzi
    have hx' := hMono ⌈L i⌉₊ (le_max_left k q) hxi
    have hy' := hMono ⌈L i⌉₊ (le_max_right k q) hyi
    exact Or.inr (hzi (H ⌈L i⌉₊ (max k q)) hx' hy')

end QG.Scalar.Dynamics.Radiation
