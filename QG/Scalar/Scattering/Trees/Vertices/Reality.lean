import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import QG.Scalar.Scattering.Trees.Vertices.Reflection
import QG.Scalar.Scattering.Trees.Vertices.Conjugation

noncomputable section
open Filter
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem insertWave_conj (k : ι → Four) (A : Finset ι) (v : Mode)
    (t : ι → ℝ) (X : Four) :
    insertWave (-k) A (modeConj v) t X = modeConj (insertWave k A v t X) := by
  have hcis (s : ℝ) : conj (cis s) = cis (-s) := by simp [cis, ← Complex.exp_conj]
  simp only [insertWave, modeConj_real_smul, modeConj_smul, hcis, Pi.neg_apply,
    Finset.sum_neg_distrib]
  simp [minkowski, neg_mul, add_comm]

private theorem modeConj_add (v w : Mode) :
    modeConj (v + w) = modeConj v + modeConj w := by
  simpa only [modeConjCLE_apply] using modeConjCLE.map_add v w

private theorem modeConj_sum {α : Type*} (A : Finset α) (f : α → Mode) :
    modeConj (∑ i ∈ A, f i) = ∑ i ∈ A, modeConj (f i) := by
  simpa only [modeConjCLE_apply] using map_sum modeConjCLE f A

private theorem eventually_tree_det_pos (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ι → ℝ), 0 < (-(tensorMetric c (partialTree c k u j t) 0).det).re := by
  have hv : ContDiffAt ℝ ∞ (fun t : ι → ℝ => partialTree c k u j t 0) 0 :=
    (smooth_partialTree_fixed c k u j).comp 0 (f := fun t : ι → ℝ => (t, (0 : Four)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hm : ContDiffAt ℝ ∞ (fun t : ι → ℝ => tensorMetric c (partialTree c k u j t) 0) 0 :=
    contDiffAt_const.add (hv.fst.const_smul c.vertex)
  have hc : ContinuousAt (fun t : ι → ℝ => (-(tensorMetric c (partialTree c k u j t) 0).det).re) 0 :=
    Complex.continuous_re.continuousAt.comp (smooth_matrix_det hm).neg.continuousAt
  refine continuousAt_const.eventually_lt hc ?_
  simp [tensorMetric, partialTree_zero, det_eta]

private theorem partialTree_conj (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) :
    partialTree c (-k) (modeConj ∘ u) j = fun t X => modeConj (partialTree c k u j t X) := by
  induction j with
  | zero =>
    funext t X
    simp only [partialTree, Function.comp_apply, insertWave_conj, modeConj_sum]
  | succ j ih =>
    have he : (euler c ∘ partialTree c (-k) (modeConj ∘ u) j) =ᶠ[𝓝 0]
        (modeConj ∘ (euler c ∘ partialTree c k u j)) := by
      filter_upwards [eventually_tree_det_pos c k u j] with t ht
      change euler c (partialTree c (-k) (modeConj ∘ u) j t) =
        modeConj (euler c (partialTree c k u j t))
      rw [ih]
      exact euler_conj c (partialTree c k u j t) ht
    have hcoeff (A : Finset ι) :
        coefficient A (euler c ∘ partialTree c (-k) (modeConj ∘ u) j) =
          modeConj (coefficient A (euler c ∘ partialTree c k u j)) :=
      (coefficient_congr A he).trans (coefficient_modeConj A (euler c ∘ partialTree c k u j))
    funext t X
    simp only [partialTree, hcoeff, squareMass_neg, deDonder_conj, insertWave_conj,
      congrFun (congrFun ih t) X, modeConj_sum, modeConj_add]

theorem tree_conj (c : Constants) (k : ι → Four) (u : ι → Mode) :
    tree c k (modeConj ∘ u) = conj (tree c k u) := by
  rw [← tree_neg c k (modeConj ∘ u)]
  let j := Fintype.card ι - 3
  have hL : (lagrangian c ∘ partialTree c (-k) (modeConj ∘ u) j) =ᶠ[𝓝 0]
      (conj ∘ (lagrangian c ∘ partialTree c k u j)) := by
    filter_upwards [eventually_tree_det_pos c k u j] with t ht
    change lagrangian c (partialTree c (-k) (modeConj ∘ u) j t) =
      conj (lagrangian c (partialTree c k u j t))
    rw [partialTree_conj]
    exact lagrangian_conj c (partialTree c k u j t) ht
  exact (coefficient_congr Finset.univ hL).trans
    (coefficient_conj Finset.univ (lagrangian c ∘ partialTree c k u j))

private theorem spatialPolarization_conj (T : Mat3) :
    modeConj (spatialPolarization T) = spatialPolarization T := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (map_zero (starRingEnd ℂ))
  change conj ((spatialPolarization T).1 i j) = (spatialPolarization T).1 i j
  induction i using Fin.cases with
  | zero => simp [spatialPolarization]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [spatialPolarization]
    | succ j => simp [spatialPolarization]

private theorem basisMode_conj (k : Space3) (a : Component) :
    modeConj (basisMode k a) = basisMode k a := by
  rcases a with ⟨i, j⟩ | u
  · exact spatialPolarization_conj _
  · exact Prod.ext (Matrix.ext fun _ _ => map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))

theorem treeEntry_real (c : Constants) {r s : ℕ} (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) : conj (treeEntry c p q i j) = treeEntry c p q i j := by
  let k := signedLegs p q
  let u : PairIndex r s → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  change conj (tree c k u) = tree c k u
  have hu : modeConj ∘ u = u := by
    funext a
    rcases a with a | a
    · exact basisMode_conj (p a) (i a)
    · exact basisMode_conj (q a) (j a)
  rw [← tree_conj c k u, hu]

end QG.Scalar.Scattering
