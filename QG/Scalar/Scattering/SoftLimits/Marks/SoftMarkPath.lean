import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkStrip
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCross
import QG.Scalar.Scattering.Trees.Expansion.FastTreeBranch

/-! Two cubic operations from a pair back to a pair. The free clock
may occur before, between or after the vertices. The only disconnected
case returns both daughters to the original parent. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Fields

variable {m n : ℕ} {c : Constants} {D : RareGapCut} {U : ℕ → Sector 2}
  {r s : ℕ → ℝ} {b : Bool} {v : ℕ → Shell m → ℂ}

private def pairResult (c : Constants) (D : RareGapCut) (r s : ℕ → ℝ) (U : ℕ → Sector 2)
    (v : ℕ → Shell 2 → ℂ) : Prop :=
  (∀ j q, (∀ π : Equiv.Perm (Fin 2), U j (q ∘ π) = 0) → v j q = 0) ∨
    ∃ cross X Y t t' i σ, (t = r ∨ t = s) ∧ v = softMarkContraction cross c D X Y t t' U i σ

private inductive PairPath (c : Constants) (D : RareGapCut) (r s : ℕ → ℝ) (U : ℕ → Sector 2) :
    ℕ → {m : ℕ} → (ℕ → Shell m → ℂ) → Prop where
  | start (i : Spins 2) (σ : Equiv.Perm (Fin 2)) : PairPath c D r s U 0 (softMarkStart U i σ)
  | openPair (i : Spins 2) (σ : Equiv.Perm (Fin 2)) (X : SoftMarkArrow) (t : ℕ → ℝ)
      (τ : _) (ht : t = r ∨ t = s) : PairPath c D r s U 1
      (softMarkPerm τ (softMarkSplit c D X t (softMarkStart U i σ)))
  | merged (i : Spins 2) (σ : Equiv.Perm (Fin 2)) (X : SoftMarkArrow) (t : ℕ → ℝ)
      (τ : _) (ht : t = r ∨ t = s) : PairPath c D r s U 1
      (softMarkPerm τ (softMarkJoin c D X t (softMarkStart U i σ)))
  | pair (τ : Equiv.Perm (Fin 2)) {w : ℕ → Shell 2 → ℂ} (h : pairResult c D r s U w) : PairPath c D r s U 2 (softMarkPerm τ w)
  | four (w : ℕ → Shell 4 → ℂ) : PairPath c D r s U 2 w
  | longer {n m : ℕ} (w : ℕ → Shell m → ℂ) : PairPath c D r s U (n+3) w

private theorem perm_comp (π τ : Equiv.Perm (Fin m)) (v : ℕ → Shell m → ℂ) :
    softMarkPerm π (softMarkPerm τ v) = softMarkPerm (τ.trans π) v := rfl

private theorem PairPath.perm (h : PairPath c D r s U n v) (π : Equiv.Perm (Fin m)) :
    PairPath c D r s U n (softMarkPerm π v) := by
  cases h with
  | start i σ => exact .start i (σ.trans π)
  | openPair i σ X t τ ht => rw [perm_comp]; exact .openPair i σ X t _ ht
  | merged i σ X t τ ht => rw [perm_comp]; exact .merged i σ X t _ ht
  | pair τ h => rw [perm_comp]; exact .pair _ h
  | four => exact .four _
  | longer => exact .longer _

private theorem PairPath.split {w : ℕ → Shell (m+1) → ℂ} (h : PairPath c D r s U n w)
    (Y : SoftMarkArrow) (t' : ℕ → ℝ) (ht' : t' = r ∨ t' = s) :
    PairPath c D r s U (n+1) (softMarkSplit c D Y t' w) := by
  cases h with
  | start i σ => exact .openPair i σ Y t' (Equiv.refl _) ht'
  | openPair => exact .four _
  | merged i σ X t τ ht =>
    rw [softMark_sum]
    exact .pair (Equiv.refl _) (.inr ⟨false,X,Y,t,t',i,σ,ht,rfl⟩)
  | pair | four | longer => exact .longer _

private theorem PairPath.join {w : ℕ → Shell (m+2) → ℂ} (h : PairPath c D r s U n w)
    (Y : SoftMarkArrow) (t' : ℕ → ℝ) (ht' : t' = r ∨ t' = s) :
    PairPath c D r s U (n+1) (softMarkJoin c D Y t' w) := by
  cases h with
  | start i σ => exact .merged i σ Y t' (Equiv.refl _) ht'
  | openPair i σ X t τ ht =>
    refine PairPath.pair (Equiv.refl _) (w := softMarkJoin c D Y t'
      (softMarkPerm τ (softMarkSplit c D X t (softMarkStart U i σ)))) ?_
    rcases softMark_cross c D X Y t t' U i σ τ with hret | ⟨X',Y',he⟩
    · exact .inl fun j q hq => hret j q fun π => congrFun (hq π) i
    · exact .inr ⟨true,X',Y',t,t',i,σ,ht,he⟩
  | pair | four | longer => exact .longer _

private theorem stripped_path {i : Spins m}
    (h : FastTreeBranchFrom (fun _ => True) c D r s U n b i v) :
    PairPath c D r s U n (softMarkStrip (if b then s else r) v) := by
  induction h with
  | start i =>
    rw [ite_eq_right (by decide),softMarkStrip_start]
    exact .start i (Equiv.refl _)
  | @perm n m b i v _ σ ih =>
    change PairPath _ _ _ _ _ _ (softMarkStrip (if b then s else r) (softMarkPerm σ v))
    rw [softMarkStrip_perm]
    exact ih.perm σ
  | clock _ ih =>
    simp only [ite_true,softMarkStrip_clock]
    exact ih
  | @split n m b i v x y d _ V _ ih =>
    rw [softMarkStrip_split]
    exact ih.split _ _ (by split <;> simp)
  | @join n m b i v x y d _ V _ ih =>
    rw [softMarkStrip_join]
    exact ih.join _ _ (by split <;> simp)

/-- The leading path is diagonal up to permutation, or is a
connected contraction at a first date taken from the two ends. -/
theorem softMark_path {i : Spins 2} {w : ℕ → Shell 2 → ℂ}
    (h : FastTreeBranchFrom (fun _ => True) c D r s U 2 true i w) :
    ∃ (τ : Equiv.Perm (Fin 2)) (v : ℕ → Shell 2 → ℂ), softMarkStrip s w = softMarkPerm τ v ∧
      ((∀ j q, (∀ π : Equiv.Perm (Fin 2), U j (q ∘ π) = 0) → v j q = 0) ∨
        ∃ cross X Y t t' l σ, (t = r ∨ t = s) ∧
          v = softMarkContraction cross c D X Y t t' U l σ) := by
  have hv : PairPath c D r s U 2 (softMarkStrip s w) := stripped_path h
  generalize softMarkStrip s w = v at hv ⊢
  cases hv with
  | pair τ hresult => exact ⟨τ,_,rfl,hresult⟩

end QG.Scalar.Scattering
