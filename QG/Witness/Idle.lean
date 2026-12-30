import QG.Witness.Dilation

/-! Separable idle extensions of event operations on the global algebra. Use the same Kraus
column at every idle coordinate. -/

noncomputable section
open Filter TopologicalSpace
open scoped Topology InnerProductSpace Classical ENNReal
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {R : Type}

/-- Finite parts as in the separability proof, now on the idle index. -/
abbrev joint (H : Hilbert) (R : Type) [Countable R] : Hilbert where
  E := Idle H R
  separable := by
    let partialSum (s : Finset R) (x : ↥s → H.E) := ∑ i : s, idleAxis H i.val (x i)
    let D := ⋃ s : Finset R, Set.range (partialSum s)
    have hD : IsSeparable D := by
      refine IsSeparable.iUnion fun s => isSeparable_range ?_
      exact continuous_finsetSum _ fun i _ =>
        (idleAxis H i.val).continuous.comp (continuous_apply i)
    have hd : Dense D := by
      intro v
      refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
        (Eventually.of_forall fun s => ?_)
      refine Set.mem_iUnion.mpr ⟨s, fun i => v i.val, ?_⟩
      exact Finset.sum_coe_sort s (fun i => idleAxis H i (v i))
    exact hd.isSeparable_iff.mp hD

def unitBlock (i j : R) (T : Op K) : Idle K R →L[ℂ] Idle K R :=
  (idleAxis K i).comp (T.comp (idleAxis K j).adjoint)

theorem unitBlockEntry (i j : R) (T : Op K) (x y : Idle K R) :
    ⟪x,unitBlock i j T y⟫_ℂ = ⟪x i,T (y j)⟫_ℂ := by
  rw [unitBlock, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, idleAxisAdjoint]
  exact lp.inner_single_right _ _ _

namespace Kraus
variable {M : Operation H K} (k : Kraus M)

theorem idleMass (x : Idle H R) :
    HasSum (fun j => ‖amplify R (k.V j) x‖ ^ 2) (∑' i, ∑' j, ‖k.V j (x i)‖ ^ 2) ∧
      (∑' i, ∑' j, ‖k.V j (x i)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have hs := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
    (fun i => k.bound (x i)) (idleSquare x).summable
  exact ⟨swapSquares (f := fun i j => ‖k.V j (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun i => (k.sum (x i)).hasSum) (fun j => idleSquare (amplify R (k.V j) x)) hs.hasSum,
    hasSum_le (fun i => k.bound (x i)) hs.hasSum (idleSquare x)⟩

def column (R : Type) [Countable R] :
    Idle H R →L[ℂ] Idle (joint K R) k.index :=
  stack (H := joint H R) (K := joint K R) (fun j => amplify R (k.V j))
    (fun x => (k.idleMass x).1.summable)
    (fun x => (k.idleMass x).1.tsum_eq.trans_le (k.idleMass x).2)

theorem columnBound (R : Type) [Countable R] : ‖k.column R‖ ≤ 1 :=
  stackBound (H := joint H R) (K := joint K R) _ _ _

end Kraus

variable [Countable R]

def extendOp (R : Type) [Countable R] (M : Operation H K) :
    Operation (joint H R) (joint K R) :=
  let k := Classical.choice (hasKraus M)
  dilation (H := joint H R) (k.column R) (k.columnBound R)

theorem extendedBlock (M : Operation H K) (i j : R) (B : Op K) :
    (extendOp R M).pull (unitBlock i j B) = unitBlock i j (M.pull B) := by
  let k := Classical.choice (hasKraus M)
  apply operatorDiag (H := joint H R)
  intro x
  change ⟪x,dilatedPull (H := joint H R) (k.column R) (unitBlock i j B) x⟫_ℂ = _
  rw [unitBlockEntry]
  apply (dilatedPair (H := joint H R) (k.column R) _ x x).unique
  apply (k.pair B (x i) (x j)).congr_fun
  intro r
  exact unitBlockEntry i j B (amplify R (k.V r) x) _

theorem extendedIdentity (R : Type) [Countable R] (M : Operation H K) :
    (extendOp R M).pull 1 = amplify R (M.pull 1) := by
  let k := Classical.choice (hasKraus M)
  have eq {G : Hilbert} (v : G.E) : ⟪v,(1 : Op G) v⟫_ℂ = ↑(‖v‖ ^ 2) := by
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_pow]
  apply operatorDiag (H := joint H R)
  intro x
  change ⟪x,dilatedPull (H := joint H R) (k.column R) 1 x⟫_ℂ = _
  have lhs := dilatedPair (H := joint H R) (k.column R) 1 x x
  simp only [eq] at lhs
  have rhs := lp.hasSum_inner (𝕜 := ℂ) x (amplify R (M.pull 1) x)
  rw [← lhs.tsum_eq, ← rhs.tsum_eq, ← Complex.ofReal_tsum]
  change ((∑' j, ‖amplify R (k.V j) x‖ ^ 2 : ℝ) : ℂ) = _
  rw [(k.idleMass x).1.tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  have h := (k.reading 1 (x i)).tsum_eq
  simp only [eq, ← Complex.ofReal_tsum] at h
  exact h

theorem extendedTotal (R : Type) [Countable R] (M : Operation H K) (h : M.pull 1 = 1) :
    (extendOp R M).pull 1 = 1 := by
  rw [extendedIdentity, h]
  exact ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)

def extendChannel (R : Type) [Countable R] (P : Channel H K) :
    Channel (joint H R) (joint K R) :=
  ⟨extendOp R P.toOperation, extendedTotal R _ P.total⟩

theorem extendedState (P : Channel H K) (ρ : Density (Idle H R)) :
    ∃ σ : Density (Idle K R), Applies P ρ σ ∧
      ∀ B, σ.read B = ρ.read ((extendChannel R P).pull B) := by
  let Q := extendChannel R P
  have hp : Q.probability ρ = 1 := by
    change (ρ.read (Q.pull 1)).re = _
    rw [Q.total, readOne (H := joint H R)]
    rfl
  obtain ⟨σ,_,he⟩ := conditionalOfPositive Q.toOperation ρ (hp.symm ▸ zero_lt_one)
  simp only [hp, one_smul] at he
  refine ⟨σ, fun i j B => ?_, fun B => (he B).symm⟩
  rw [← readBlock, ← readBlock]
  exact (he (unitBlock i j B)).symm.trans (congrArg ρ.read (extendedBlock _ _ _ _))

theorem appliesIffRead (P : Channel H K) (ρ : Density (Idle H R)) (σ : Density (Idle K R)) :
    Applies P ρ σ ↔ ∀ B, σ.read B = ρ.read ((extendChannel R P).pull B) := by
  obtain ⟨τ,ht,he⟩ := extendedState P ρ
  have hi : Applies P ρ σ ↔ ∀ i j B, block σ i j B = block τ i j B := by
    exact ⟨fun h i j B => (h i j B).trans (ht i j B).symm,
      fun h i j B => (h i j B).trans (ht i j B)⟩
  rw [hi, sameReadings]
  simp only [he]

end QG.Witness
