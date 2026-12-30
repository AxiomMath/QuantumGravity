import QG.ScalarModel.BlackHoles.Walk
import QG.Witness.Idle

/-! The body Hilbert sum, vacuum coordinate and copied free evolution of the walk. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Recognition QG.Witness
open scoped Classical InnerProductSpace ENNReal Topology

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} (d : Mesh s)

/-- Every level retains exactly its stationary dimension in body labels. -/
abbrev VisitBodyIndex := Σ m : ℕ, Fin (dimension d m)

/-- The canonical separable Hilbert sum of one physical Fock factor over
each stationary body axis. -/
abbrev visitHilbert (H : Hilbert) : Hilbert := joint H (VisitBodyIndex d)

/-- The summand belonging to one body axis. -/
def visitBody (H : Hilbert) (m : ℕ) (j : Fin (dimension d m)) : Iso H (visitHilbert d H) where
  toLinearMap := lp.lsingle (E := fun _ : VisitBodyIndex d => H.E) 2 (⟨m, j⟩ : VisitBodyIndex d)
  norm_map' := lp.norm_single (E := fun _ : VisitBodyIndex d => H.E)
    (by norm_num : 0 < (2 : ENNReal)) (⟨m, j⟩ : VisitBodyIndex d)

@[simp] theorem visitBody_apply (H : Hilbert) (m : ℕ) (j : Fin (dimension d m)) (v : H.E) :
    visitBody d H m j v = lp.single 2 (⟨m, j⟩ : VisitBodyIndex d) v := rfl

theorem visit_dimension_zero : dimension d 0 = 1 := by
  simp [dimension, Driven.dim]

/-- The unique ground body axis, carrying the outgoing physical Fock space. -/
def visitEmpty (H : Hilbert) : Iso H (visitHilbert d H) :=
  visitBody d H 0 ⟨0, by simp [visit_dimension_zero]⟩

theorem visitBody_ground (H : Hilbert) (j : Fin (dimension d 0)) :
    visitBody d H 0 j = visitEmpty d H := by
  have hj : j.val < 1 := lt_of_lt_of_eq j.isLt (visit_dimension_zero d)
  have he : j = ⟨0, by simp [visit_dimension_zero]⟩ := by
    apply Fin.ext
    change j.val = 0
    omega
  simp [visitEmpty, he]

theorem visitBody_separate (H : Hilbert) (m n : ℕ) (j : Fin (dimension d m)) (k : Fin (dimension d n))
    (hne : (m, j.val) ≠ (n, k.val)) (v u : H.E) :
    ⟪visitBody d H m j v, visitBody d H n k u⟫_ℂ = 0 := by
  have hi : (⟨m, j⟩ : VisitBodyIndex d) ≠ ⟨n, k⟩ :=
    fun h => hne (congrArg (fun b : VisitBodyIndex d => (b.1, b.2.val)) h)
  simp only [visitBody_apply, lp.inner_single_left, lp.single_apply_ne _ _ _ hi, inner_zero_right]

theorem visitBody_dense (H : Hilbert) :
    Dense (Submodule.span ℂ (⋃ m, ⋃ j, Set.range (visitBody d H m j)) : Set (visitHilbert d H).E) := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (Eventually.of_forall fun f => Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_)
  exact Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨i.2, ⟨v i, rfl⟩⟩⟩

/-- Copy the same free Fock unitary on every body summand. -/
def visitFreeLift {H : Hilbert} (S : Unitary H H) :
    Unitary (visitHilbert d H) (visitHilbert d H) where
  toLinearEquiv :=
    { (amplify (VisitBodyIndex d) (unitaryOp S)).toLinearMap with
      invFun := amplify (VisitBodyIndex d) (unitaryOp S.symm)
      left_inv := fun v => lp.ext (funext fun i => S.symm_apply_apply (v i))
      right_inv := fun v => lp.ext (funext fun i => S.apply_symm_apply (v i)) }
  norm_map' := amplifyUnit S

@[simp] theorem visitFreeLift_apply {H : Hilbert} (S : Unitary H H)
    (v : (visitHilbert d H).E) (i : VisitBodyIndex d) :
    visitFreeLift d S v i = S (v i) := rfl

theorem visitFreeLift_body {H : Hilbert} (S : Unitary H H) (m : ℕ) (j : Fin (dimension d m)) (v : H.E) :
    visitFreeLift d S (visitBody d H m j v) = visitBody d H m j (S v) := by
  apply lp.ext
  funext i
  rw [visitFreeLift_apply, visitBody_apply, visitBody_apply]
  by_cases hi : i = (⟨m, j⟩ : VisitBodyIndex d)
  · subst i
    simp
  · rw [lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi, map_zero]

end QG.Scalar.Microscopic
