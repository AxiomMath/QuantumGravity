import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk
import Mathlib.Logic.Equiv.Fin.Rotate

/-! An ordered walk can act on a sector after prepending an untouched slot. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Fields

/-- Prepend the one-particle profile to an ordered sector. -/
def fastTreeCons {m : ℕ} (g : Amp) (v : Sector m) : Sector (m+1) :=
  fun k s => g (k 0) (s 0) * v (Fin.tail k) (Fin.tail s)

private def fastTreeCons_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  (finSuccEquiv m).permCongr.symm (σ.optionCongr)

private theorem fastTreeCons_perm_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    fastTreeCons_perm σ 0 = 0 := by
  simp [fastTreeCons_perm]

private theorem fastTreeCons_perm_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    fastTreeCons_perm σ i.succ = (σ i).succ := by
  simp [fastTreeCons_perm]

private theorem fastTreeCons_perm_tail {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m))
    (k : Fin (m+1) → α) :
    Fin.tail (k ∘ fastTreeCons_perm σ) = Fin.tail k ∘ σ := by
  funext i
  change k (fastTreeCons_perm σ i.succ) = k (σ i).succ
  rw [fastTreeCons_perm_succ]

private theorem fastTreeCons_rotate {m : ℕ} {α : Type*} (k : Fin (m+1) → α) :
    k ∘ finRotate (m+1) = Fin.snoc (Fin.tail k) (k 0) := by
  rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
  rfl

private theorem fastTreeCons_rotate_symm {m : ℕ} {α : Type*} (k : Fin m → α) (q : α) :
    Fin.snoc k q ∘ (finRotate (m+1)).symm = Fin.cons q k := by
  funext i
  simp only [Function.comp_apply, Fin.snoc_eq_cons_rotate, Equiv.apply_symm_apply]

private theorem fastTreeCons_snoc_zero {m : ℕ} {α : Type*} (k : Fin (m+1) → α) (q : α) :
    @Fin.snoc (m+1) (fun _ => α) k q 0 = k 0 :=
  Fin.snoc_castSucc (α := fun _ => α) q k (0 : Fin (m+1))

private theorem fastTreeCons_snoc_one {m : ℕ} {α : Type*} (k : Fin (m+2) → α) (q : α) :
    @Fin.snoc (m+2) (fun _ => α) k q 1 = k 1 :=
  Fin.snoc_castSucc (α := fun _ => α) q k (1 : Fin (m+2))

private theorem fastTreeCons_snoc_tail {m : ℕ} {α : Type*} (k : Fin (m+1) → α) (q : α) :
    Fin.tail (@Fin.snoc (m+1) (fun _ => α) k q) =
      @Fin.snoc m (fun _ => α) (Fin.tail k) q := by
  rw [← Fin.tail_cons (α := fun _ : Fin (m+2) => α) (k 0) (Fin.snoc (Fin.tail k) q),
    Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

/-- Move the untouched slot behind the active slots for the split, then restore it. -/
private theorem fastTreeCons_split {m : ℕ} (K : FastTreeKernel) (g : Amp)
    (v : Sector (m+1)) :
    fastTreePerm (finRotate (m+3))
      (fastTreeSplit K (fastTreePerm (finRotate (m+2)).symm (fastTreeCons g v))) =
    fastTreeCons g (fastTreeSplit K v) := by
  funext k s
  simp only [fastTreePerm, fastTreeCons_rotate, fastTreeSplit, fastTreeIncident,
    fastTreeCons_snoc_zero, fastTreeCons_snoc_one, fastTreeCons_snoc_tail,
    Fin.cons_snoc_eq_snoc_cons, fastTreeCons_rotate_symm, fastTreeCons, Fin.cons_zero,
    Fin.tail_cons, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

/-- The restored slot is constant along the daughter fibre of the join. -/
private theorem fastTreeCons_join {m : ℕ} (K : FastTreeKernel) (g : Amp)
    (v : Sector (m+2)) :
    fastTreePerm (finRotate (m+2))
      (fastTreeJoin K (fastTreePerm (finRotate (m+3)).symm (fastTreeCons g v))) =
    fastTreeCons g (fastTreeJoin K v) := by
  funext k s
  simp only [fastTreePerm, fastTreeCons_rotate, fastTreeJoin, fastTreeDaughters,
    fastTreeCons_snoc_zero, fastTreeCons_snoc_tail, Fin.cons_snoc_eq_snoc_cons,
    fastTreeCons_rotate_symm, fastTreeCons, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

/-- Prepending an arbitrary scale- and test-dependent profile preserves the walk degree. -/
theorem FastTreeWalk.cons {ι : Type} {n m d : ℕ} {c : Constants} {D : RareGapCut}
    {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
    (g : ℕ → ι → Amp) :
    FastTreeWalk c D (fun j a => fastTreeCons (g j a) (u j a)) d
      (fun j a => fastTreeCons (g j a) (v j a)) := by
  induction h with
  | start => exact .start
  | zero =>
    exact FastTreeWalk.zero.congr fun _ _ => .of_forall fun k => by
      funext s
      simp [fastTreeCons]
  | add _ _ ih ih' =>
    exact (ih.add ih').congr fun _ _ => .of_forall fun k => by
      funext s
      simp only [fastTreeCons, Pi.add_apply, mul_add]
  | spin _ b ih =>
    exact (ih.spin (fun s => b (Fin.tail s))).congr fun _ _ => .of_forall fun k => by
      funext s
      exact mul_left_comm _ _ _
  | perm _ σ ih =>
    exact (ih.perm (fastTreeCons_perm σ)).congr fun _ _ => .of_forall fun k => by
      funext s
      simp only [fastTreePerm, fastTreeCons, Function.comp_apply, fastTreeCons_perm_zero,
        fastTreeCons_perm_tail]
  | @split m d v _ V ih =>
    exact (((ih.perm (finRotate (m+2)).symm).split V).perm (finRotate (m+3))).congr
      fun j a => .of_forall fun k => congrFun (fastTreeCons_split _ (g j a) (v j a)) k
  | @join m d v _ V ih =>
    exact (((ih.perm (finRotate (m+3)).symm).join V).perm (finRotate (m+2))).congr
      fun j a => .of_forall fun k => congrFun (fastTreeCons_join _ (g j a) (v j a)) k
  | @congr m d v w _ he ih =>
    have htail : Measure.QuasiMeasurePreserving (Fin.tail : Shell (m+1) → Shell m) volume volume :=
      Measure.quasiMeasurePreserving_snd.comp (fastTreeHead_preserving m).quasiMeasurePreserving
    apply ih.congr
    intro j a
    filter_upwards [htail.ae (he j a)] with k hk
    change v j a (Fin.tail k) = w j a (Fin.tail k) at hk
    funext s
    simp only [fastTreeCons, hk]

end QG.Scalar.Scattering
