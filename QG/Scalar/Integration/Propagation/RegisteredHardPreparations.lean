import QG.Scalar.Scattering.AnnularFrames.CellContinuationPreparation

/-! Finite sums of the simultaneous raw site inputs from Volume I. The cut on the number of
sites, total arity and number of summands can grow independently of the translation and
profile bounds. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Scattering.AnnularFrame

set_option autoImplicit false

variable {c : Constants} {x : Realized c} (p : Packets x)

/-- One labelled site tensor, before the slow band and the background
have been joined. The bounds are in Cartesian wave-number coordinates. -/
def tensors {m n : ℕ} {a : Fin m → ℕ}
    (e : (Σ j, Fin (a j)) ≃ Fin n) (B : ℝ≥0) : Set x.H.E :=
  {u | ∃ (Y : Fin m → Space3) (v : ∀ j, Sector (a j)),
    (∀ j, ‖Y j‖ ≤ B) ∧ (∀ j k s, ‖v j k s‖ ≤ B) ∧
    (∀ j k, (¬ ∀ l, ‖k l‖ ≤ B) → v j k = 0) ∧
    (∀ j k s l, Screen (k l) fun b => v j k (Function.update s l b)) ∧
    (∀ j, Differentiable ℝ (v j)) ∧ (∀ j k, ‖fderiv ℝ (v j) k‖₊ ≤ B) ∧
    rawLayerInject p (rawTranslatedHardWave e Y v) = u}

/-- All enumerations are allowed at fixed finite cutoffs. -/
def hard (N : ℕ) (B : ℝ≥0) : Set x.H.E :=
  ⋃ m : Fin (N+1), ⋃ n : Fin (N+1), ⋃ a : Fin m.val → Fin (N+1),
    ⋃ e : (Σ j, Fin (a j).val) ≃ Fin n.val, closure (tensors p e B)

theorem hard_compact (N : ℕ) (B : ℝ≥0) : IsCompact (hard p N B) := by
  classical
  refine isCompact_iUnion fun m => isCompact_iUnion fun n =>
    isCompact_iUnion fun a => isCompact_iUnion fun e => ?_
  exact rawTranslatedHardList_compactClosure_of_fderiv p e B B B B.coe_nonneg B

theorem mem_hard {N m n : ℕ} {a : Fin m → ℕ}
    (hm : m ≤ N) (hn : n ≤ N) (ha : ∀ j, a j ≤ N)
    (e : (Σ j, Fin (a j)) ≃ Fin n) (B : ℝ≥0) :
    tensors p e B ⊆ hard p N B := by
  let b : Fin m → Fin (N+1) := fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩
  intro v hv
  exact mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm⟩, mem_iUnion.mpr
    ⟨⟨n, Nat.lt_succ_of_le hn⟩, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨e, subset_closure hv⟩⟩⟩⟩

/-- Include the actual vacuum as well as arbitrary finite superpositions
with the given layer bounds. -/
def fluctuations (N : ℕ) (B : ℝ≥0) : Set x.H.E :=
  {x.o} ∪ ⋃ m : Fin (N+1),
    (fun v : Fin m.val → x.H.E => ∑ j, v j) '' (univ.pi fun _ => hard p N B)

theorem fluctuations_compact (N : ℕ) (B : ℝ≥0) :
    IsCompact (fluctuations p N B) := by
  refine isCompact_singleton.union (isCompact_iUnion fun m => ?_)
  exact (isCompact_univ_pi fun _ : Fin m.val => hard_compact p N B).image
    (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)

theorem sum_mem_fluctuations {N m : ℕ} {B : ℝ≥0} (hm : m ≤ N)
    (v : Fin m → x.H.E) (hv : ∀ j, v j ∈ hard p N B) :
    (∑ j, v j) ∈ fluctuations p N B :=
  Or.inr (mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm⟩,
    v, (fun j _ => hv j), rfl⟩)

end QG.Scalar.Integration.RegisteredContinuation
