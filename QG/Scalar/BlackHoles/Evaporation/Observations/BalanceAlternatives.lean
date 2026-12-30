import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

/-! The orthogonal sums underlying the canonical balance alternatives. -/

noncomputable section

open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Evaporation

/-- Closed ranges for the before outcome and the successful setting-level atoms.
For the canonical balance the setting index is `Live B`. -/
structure BalanceRanges (H : Hilbert) (ι : Type) where
  beforeSpace : Submodule ℂ H.E
  atomSpace : ι × ℕ → Submodule ℂ H.E
  beforeClosed : IsClosed (beforeSpace : Set H.E)
  atomClosed : ∀ q, IsClosed (atomSpace q : Set H.E)
  beforeApart : ∀ q, beforeSpace ⟂ atomSpace q
  atomApart : Pairwise fun q p => atomSpace q ⟂ atomSpace p

namespace BalanceRanges

open private hasSum_projections from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
open QG.ScalarModel.BH.IdleLaw (projectBetween)

variable {H : Hilbert} {ι : Type} (A : BalanceRanges H ι)

private instance beforeComplete : CompleteSpace A.beforeSpace :=
  A.beforeClosed.completeSpace_coe

private instance atomComplete (q : ι × ℕ) : CompleteSpace (A.atomSpace q) :=
  (A.atomClosed q).completeSpace_coe

/-- The before projection on the supplied closed range. -/
def before : Op H := A.beforeSpace.starProjection

/-- The successful atom on one setting and occupation level. -/
def atom (l : ι) (m : ℕ) : Op H := (A.atomSpace (l,m)).starProjection

private def afterSpace : Submodule ℂ H.E := (⨆ q, A.atomSpace q).topologicalClosure

private def emptySpace : Submodule ℂ H.E := (⨆ l, A.atomSpace (l,0)).topologicalClosure

private instance afterComplete : CompleteSpace A.afterSpace := by
  unfold afterSpace
  infer_instance

private instance emptyComplete : CompleteSpace A.emptySpace := by
  unfold emptySpace
  infer_instance

/-- Projection onto the closed sum of all successful atoms. -/
def after : Op H := A.afterSpace.starProjection

/-- Projection onto the closed sum of the successful level-zero atoms. -/
def empty : Op H := A.emptySpace.starProjection

/-- The literal complementary operator in the canonical balance. -/
def missed : Op H := 1 - A.before - A.after

theorem before_project : Body.project A.before :=
  ⟨isSelfAdjoint_starProjection A.beforeSpace, A.beforeSpace.isIdempotentElem_starProjection⟩

theorem atom_project (l : ι) (m : ℕ) : Body.project (A.atom l m) :=
  ⟨isSelfAdjoint_starProjection _, Submodule.isIdempotentElem_starProjection (A.atomSpace (l,m))⟩

theorem after_project : Body.project A.after :=
  ⟨isSelfAdjoint_starProjection A.afterSpace, A.afterSpace.isIdempotentElem_starProjection⟩

theorem empty_project : Body.project A.empty :=
  ⟨isSelfAdjoint_starProjection A.emptySpace, A.emptySpace.isIdempotentElem_starProjection⟩

private theorem before_ortho_after : A.beforeSpace ⟂ A.afterSpace := by
  rw [afterSpace, Submodule.isOrtho_iff_le, Submodule.orthogonal_closure]
  exact (Submodule.isOrtho_iSup_right.mpr A.beforeApart).le

theorem before_after : A.before * A.after = 0 :=
  A.before_ortho_after.starProjection_comp_starProjection

theorem after_before : A.after * A.before = 0 :=
  A.before_ortho_after.symm.starProjection_comp_starProjection

/-- The canonical distinction between all pairs of successful atoms. -/
theorem distinct : Pairwise fun q p : ι × ℕ => A.atom q.1 q.2 * A.atom p.1 p.2 = 0 := by
  intro q p h
  exact (A.atomApart h).starProjection_comp_starProjection

/-- The successful projections sum over the product index in Hilbert norm. -/
theorem after_sum (v : H.E) : HasSum (fun q : ι × ℕ => A.atom q.1 q.2 v) (A.after v) :=
  hasSum_projections A.atomSpace A.atomApart v

/-- Summability of all occupation levels at a fixed setting. -/
theorem levels (l : ι) (v : H.E) : Summable (fun m => A.atom l m v) :=
  (hasSum_projections (fun m => A.atomSpace (l,m))
    (fun _ _ h => A.atomApart (fun he => h (congrArg Prod.snd he))) v).summable

theorem after_grouped (v : H.E) : HasSum (fun l => ∑' m, A.atom l m v) (A.after v) :=
  (A.after_sum v).prod_fiberwise fun l => (A.levels l v).hasSum

/-- Exact `Balance.alternatives` proof on these four operators. -/
theorem alternatives :
    Body.project A.before ∧ Body.project A.after ∧ A.before * A.after = 0 ∧
      (∀ l m, Body.project (A.atom l m)) ∧
      ∀ v, HasSum (fun l => ∑' m, A.atom l m v) (A.after v) :=
  ⟨A.before_project, A.after_project, A.before_after, A.atom_project, A.after_grouped⟩

/-- Exact `Balance.released` proof including every level-zero atom. -/
theorem released (v : H.E) : HasSum (fun l => A.atom l 0 v) (A.empty v) :=
  hasSum_projections (fun l => A.atomSpace (l,0))
    (fun _ _ h => A.atomApart (fun he => h (congrArg Prod.fst he))) v

theorem after_empty : A.after * A.empty = A.empty := by
  have h : A.emptySpace ≤ A.afterSpace := by
    apply Submodule.topologicalClosure_minimal
    · exact iSup_le fun l => (le_iSup A.atomSpace (l,0)).trans (Submodule.le_topologicalClosure _)
    · exact Submodule.isClosed_topologicalClosure _
  apply ContinuousLinearMap.ext
  intro v
  exact Submodule.starProjection_eq_self_iff.mpr (h (A.emptySpace.starProjection_apply_mem v))

theorem missed_project : Body.project A.missed := by
  have hb := A.before_project
  have ha := A.after_project
  have h₁ : IsSelfAdjoint (1 : Op H) := by simp [IsSelfAdjoint]
  refine ⟨(h₁.sub hb.1).sub ha.1, ?_⟩
  simp only [missed, sub_mul, mul_sub, one_mul, mul_one, hb.2, ha.2,
    A.before_after, A.after_before, sub_zero]
  abel

theorem before_missed : A.before * A.missed = 0 := by
  simp only [missed, mul_sub, mul_one, A.before_project.2, A.before_after, sub_self]

theorem after_missed : A.after * A.missed = 0 := by
  simp only [missed, mul_sub, mul_one, A.after_before, A.after_project.2, sub_self, sub_zero]

/-- The supported readings give the exact canonical failure clause. -/
theorem failure (η level waves grid ζ hard old : Op H) (bound : ℝ)
    (hsuccess : ∀ U ∈ [η,level,waves,grid,ζ], projectBetween U A.after bound)
    (hbefore : ∀ U ∈ [hard,old], projectBetween U A.before bound) :
    Body.project (1 - A.before - A.after) ∧
      ∀ U ∈ [η,level,waves,grid,ζ,hard,old], U * (1 - A.before - A.after) = 0 := by
  refine ⟨A.missed_project, fun U hU => ?_⟩
  change U * A.missed = 0
  change U ∈ [η,level,waves,grid,ζ] ++ [hard,old] at hU
  rcases List.mem_append.mp hU with hs | hb
  · rw [← (hsuccess U hs).2.2.1, mul_assoc, A.after_missed, mul_zero]
  · rw [← (hbefore U hb).2.2.1, mul_assoc, A.before_missed, mul_zero]

end BalanceRanges

end QG.Scalar.Evaporation
