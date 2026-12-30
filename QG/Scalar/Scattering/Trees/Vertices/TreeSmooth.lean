import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth
import QG.Scalar.Scattering.Trees.Vertices.PlaneSmooth
import QG.Scalar.Scattering.Trees.Vertices.Coefficients

/-! Regularity through the recursive Euler corrections. At fixed momenta
the dependence on modes is smooth even when a propagator vanishes. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem partialTree_zero (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) (z : Four) :
    partialTree c k u j 0 z = 0 := by
  induction j with
  | zero => simp [partialTree, insertWave]
  | succ j ih =>
    simp only [partialTree, ih, zero_add]
    apply Finset.sum_eq_zero
    intro A hA
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by
      rw [(Finset.mem_powersetCard.mp hA).2]
      omega)
    simp only [insertWave, Finset.prod_eq_zero hi (show (0 : ι → ℝ) i = 0 from rfl), zero_smul]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smooth_propagator {x : X} {p : X → ℝ} {v : X → Mode}
    (hp : ContDiffAt ℝ ∞ (fun y => (p y)⁻¹) x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => deDonder (p y) (v y)) x := by
  have h₁ := smooth_deDonder (p := fun _ => (1 : ℝ)) contDiffAt_const hv one_ne_zero
  simpa only [deDonder, inv_one, one_smul] using hp.fun_smul h₁

theorem smooth_partialTree (c : Constants) (k : X → ι → Four) (u : X → ι → Mode)
    (x : X) (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x) (j : ℕ)
    (hd : ∀ A : Finset ι, 2 ≤ A.card → A.card ≤ j+1 →
      ContDiffAt ℝ ∞ (fun y => (squareMass (k y) A)⁻¹) x) :
    ContDiffAt ℝ ∞ (fun z : (X × (ι → ℝ)) × Four =>
      partialTree c (k z.1.1) (u z.1.1) j z.1.2 z.2) ((x, 0), 0) := by
  let b : (X × (ι → ℝ)) × Four := ((x,0),0)
  have hbase : ContDiffAt ℝ ∞ (fun z : (X × (ι → ℝ)) × Four => z.1.1) b := contDiffAt_fst.fst
  induction j with
  | zero =>
    simp only [partialTree]
    exact ContDiffAt.sum fun i _ => smooth_insertWave _ (hk.fun_comp b hbase)
      ((contDiffAt_pi.mp hu i).fun_comp b hbase) contDiffAt_fst.snd contDiffAt_snd
  | succ j ih =>
    let v := fun y => partialTree c (k y) (u y) j
    have hv := ih fun A ha hb => hd A ha (by omega)
    have he : ContDiffAt ℝ ∞ (Function.uncurry fun y => euler c ∘ v y) (x, 0) :=
      smooth_euler c (fun z : X × (ι → ℝ) => v z.1 z.2) (x, 0) hv
        (partialTree_zero c (k x) (u x) j 0)
    simp only [partialTree]
    refine hv.add (ContDiffAt.sum fun A hA => ?_)
    have hcard := (Finset.mem_powersetCard.mp hA).2
    have hm := smooth_coefficient A (fun y => euler c ∘ v y) x he
    have hprop := smooth_propagator (p := fun y => squareMass (k y) A)
      (hd A (by omega) (by omega)) hm
    exact smooth_insertWave A (hk.fun_comp b hbase) (hprop.fun_comp b hbase) contDiffAt_fst.snd contDiffAt_snd

theorem smooth_tree (c : Constants) (k : X → ι → Four) (u : X → ι → Mode)
    (x : X) (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x)
    (hd : ∀ A ∈ internal ι, ContDiffAt ℝ ∞ (fun y => (squareMass (k y) A)⁻¹) x) :
    ContDiffAt ℝ ∞ (fun y => tree c (k y) (u y)) x := by
  let j := Fintype.card ι - 3
  let v := fun y => partialTree c (k y) (u y) j
  have hv := smooth_partialTree c k u x hk hu j fun A ha hb =>
    hd A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ha, by
      unfold j at hb
      omega⟩)
  exact smooth_coefficient Finset.univ (fun y => lagrangian c ∘ v y) x
    (smooth_lagrangian c (fun z : X × (ι → ℝ) => v z.1 z.2) (x, 0) hv
      (partialTree_zero c (k x) (u x) j 0))

theorem smooth_partialTree_fixed (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) :
    ContDiffAt ℝ ∞ (Function.uncurry (partialTree c k u j)) (0, 0) := by
  have hv := smooth_partialTree c (fun _ : ℝ => k) (fun _ => u) 0 contDiffAt_const
    contDiffAt_const j fun _ _ _ => contDiffAt_const
  exact hv.comp (0, 0) (f := fun y : (ι → ℝ) × Four => (((0 : ℝ), y.1), y.2))
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

theorem smooth_tree_modes (c : Constants) (k : ι → Four) : ContDiff ℝ ∞ (tree c k) :=
  contDiff_iff_contDiffAt.mpr fun u =>
    smooth_tree c (fun _ => k) id u contDiffAt_const contDiffAt_id fun _ _ => contDiffAt_const

theorem smooth_treeEntry (c : Constants) {r s : ℕ} (i : Spins r) (j : Spins s)
    (z : Shell r × Shell s) (hp : ∀ a, z.1 a ≠ 0) (hq : ∀ b, z.2 b ≠ 0)
    (hd : ∀ A ∈ internal (PairIndex r s), squareMass (signedLegs z.1 z.2) A ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Shell r × Shell s => treeEntry c y.1 y.2 i j) z := by
  let k := fun y : Shell r × Shell s => signedLegs y.1 y.2
  let u := fun y : Shell r × Shell s =>
    Sum.elim (fun a => basisMode (y.1 a) (i a)) (fun b => basisMode (y.2 b) (j b))
  have hk := smooth_signedLegs z hp hq
  refine smooth_tree c k u z hk (contDiffAt_pi.mpr ?_) fun A hA =>
    ((smooth_squareMass A).contDiffAt.comp z hk).inv (hd A hA)
  rintro (a | b)
  · exact (smooth_basisMode (hp a) (i a)).fun_comp z (f := fun y : Shell r × Shell s => y.1 a)
      (contDiffAt_pi.mp contDiffAt_fst a)
  · exact (smooth_basisMode (hq b) (j b)).fun_comp z (f := fun y : Shell r × Shell s => y.2 b)
      (contDiffAt_pi.mp contDiffAt_snd b)

end QG.Scalar.Scattering
