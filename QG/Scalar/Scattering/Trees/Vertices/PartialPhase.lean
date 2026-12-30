import QG.Scalar.Scattering.Trees.Vertices.CoeffLinear
import QG.Scalar.Scattering.Trees.Vertices.CoeffMonomial
import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem smooth_insertWave_space (k : ι → Four) (A : Finset ι) (v : Mode) (X : Four) :
    ContDiffAt ℝ ∞ (fun y : (ι → ℝ) × Four => insertWave k A v y.1 y.2) (0, X) :=
  smooth_insertWave A contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_snd

private theorem smooth_insertWave_value (k : ι → Four) (A : Finset ι) (v : Mode) (X : Four) :
    ContDiffAt ℝ ∞ (fun t => insertWave k A v t X) 0 :=
  (smooth_insertWave_space k A v X).comp 0 (contDiffAt_id.prodMk contDiffAt_const)

/-- With the legs and modes fixed, every inserted wave is smooth at arbitrary
position and zero coefficient vector. -/
theorem smooth_partialTree_space (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) (X : Four) :
    ContDiffAt ℝ ∞ (Function.uncurry (partialTree c k u j)) (0, X) := by
  induction j with
  | zero =>
    simp only [partialTree]
    exact ContDiffAt.sum fun i _ => smooth_insertWave_space k {i} (u i) X
  | succ j ih =>
    simp only [partialTree]
    exact ih.add (ContDiffAt.sum fun A _ => smooth_insertWave_space k A _ X)

private theorem smooth_partialTree_value (c : Constants) (k : ι → Four) (u : ι → Mode)
    (j : ℕ) (X : Four) :
    ContDiffAt ℝ ∞ (fun t => partialTree c k u j t X) 0 :=
  (smooth_partialTree_space c k u j X).comp 0 (contDiffAt_id.prodMk contDiffAt_const)

private theorem coefficient_insertWave_phase (k : ι → Four) (A B : Finset ι) (v : Mode) (X : Four) :
    coefficient A (fun t => insertWave k B v t X) =
      cis (minkowski (∑ i ∈ A, k i) X) • coefficient A (fun t => insertWave k B v t 0) := by
  have h (Y : Four) : coefficient A (fun t => insertWave k B v t Y) =
      if A = B then cis (minkowski (∑ i ∈ B, k i) Y) • v else 0 :=
    coefficient_monomial A B _
  rw [h, h]
  by_cases hAB : A = B
  · subst B
    simp [minkowski, cis]
  · simp [hAB]

private theorem coefficient_sum_insertWave_phase {J : Type} (k : ι → Four) (A : Finset ι)
    (S : Finset J) (B : J → Finset ι) (v : J → Mode) (X : Four) :
    coefficient A (fun t => ∑ j ∈ S, insertWave k (B j) (v j) t X) =
      cis (minkowski (∑ i ∈ A, k i) X) •
        coefficient A (fun t => ∑ j ∈ S, insertWave k (B j) (v j) t 0) := by
  rw [coefficient_sum A S _ (fun j _ => smooth_insertWave_value k (B j) (v j) X),
    coefficient_sum A S _ (fun j _ => smooth_insertWave_value k (B j) (v j) 0), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => coefficient_insertWave_phase k A (B j) (v j) X

/-- A spatially translated mixed coefficient carries the plane-wave phase
of exactly its selected momentum slots. -/
theorem partialTree_phase (c : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ)
    (A : Finset ι) (X : Four) :
    coefficient A (fun t => partialTree c k u j t X) =
      cis (minkowski (∑ i ∈ A, k i) X) • coefficient A (fun t => partialTree c k u j t 0) := by
  induction j with
  | zero =>
    simp only [partialTree]
    exact coefficient_sum_insertWave_phase k A Finset.univ (fun i => {i}) u X
  | succ j ih =>
    let v (B : Finset ι) :=
      deDonder (squareMass k B) (coefficient B (euler c ∘ partialTree c k u j))
    let S := (Finset.univ : Finset ι).powersetCard (j + 2)
    change coefficient A (fun t => partialTree c k u j t X +
      ∑ B ∈ S, insertWave k B (v B) t X) =
        cis (minkowski (∑ i ∈ A, k i) X) •
          coefficient A (fun t => partialTree c k u j t 0 + ∑ B ∈ S, insertWave k B (v B) t 0)
    rw [coefficient_add A (smooth_partialTree_value c k u j X)
        (ContDiffAt.sum fun B _ => smooth_insertWave_value k B (v B) X),
      coefficient_add A (smooth_partialTree_value c k u j 0)
        (ContDiffAt.sum fun B _ => smooth_insertWave_value k B (v B) 0),
      ih]
    have hs := coefficient_sum_insertWave_phase k A S id v X
    simp only [id_eq] at hs
    rw [hs, smul_add]


end QG.Scalar.Scattering
