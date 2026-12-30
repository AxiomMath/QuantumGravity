import QG.Canonical.Scattering
import Mathlib.Analysis.Calculus.FDeriv.Equiv

open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each mixed partial acquires the scale of its differentiation coordinate. -/
theorem coefficient_diagonal {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (f : (ι → ℝ) → V) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    coefficient A (fun t => f (fun i => d i * t i)) =
      (∏ i ∈ A, d i) • coefficient A f := by
  let D : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
    ContinuousLinearEquiv.piCongrRight fun i =>
      (LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i)).toContinuousLinearEquiv
  let diff (i : ι) (g : (ι → ℝ) → V) (t : ι → ℝ) := fderiv ℝ g t (Pi.single i 1)
  have direction (i : ι) : D (Pi.single i 1) = d i • Pi.single i 1 := by
    funext j
    let basis : ι → ℝ := Pi.single i 1
    change d j * basis j = d i * basis j
    by_cases h : j = i
    · subst j
      rfl
    · simp [basis, Pi.single_eq_of_ne h]
  have step (i : ι) (g : (ι → ℝ) → V) (a : ℝ) :
      diff i (a • (g ∘ D)) = (d i * a) • (diff i g ∘ D) := by
    funext t
    change fderiv ℝ (a • (g ∘ D)) t (Pi.single i 1) =
      (d i * a) • fderiv ℝ g (D t) (Pi.single i 1)
    rw [fderiv_const_smul_field, Pi.smul_apply, D.comp_right_fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, direction, map_smul, smul_smul, mul_comm a (d i)]
  have fold (L : List ι) :
      L.foldr diff (f ∘ D) = (L.map d).prod • (L.foldr diff f ∘ D) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.foldr_cons, List.foldr_cons, ih, step, List.map_cons, List.prod_cons]
  have h := congrFun (fold A.toList) 0
  have hD : f ∘ D = fun t => f (fun i => d i * t i) := rfl
  rw [hD, Finset.prod_map_toList, Pi.smul_apply, Function.comp_apply, map_zero] at h
  exact h

theorem deDonder_real_smul (p a : ℝ) (v : Mode) :
    deDonder p (a • v) = a • deDonder p v := by
  have htrace : traceWith eta (a • v.1) = a • traceWith eta v.1 := by
    simp only [traceWith, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]
  unfold deDonder
  rw [smul_comm a p⁻¹]
  apply congrArg (fun w : Mode => p⁻¹ • w)
  refine Prod.ext ?_ rfl
  change eta * (a • v.1) * eta - (traceWith eta (a • v.1) / 2) • eta =
    a • (eta * v.1 * eta - (traceWith eta v.1 / 2) • eta)
  rw [Matrix.mul_smul, Matrix.smul_mul, htrace, smul_div_assoc, smul_assoc, smul_sub]

omit [Fintype ι] [DecidableEq ι] in
private theorem insertWave_diagonal (k : ι → Four) (A : Finset ι) (v : Mode)
    (d t : ι → ℝ) (z : Four) :
    insertWave k A ((∏ i ∈ A, d i) • v) t z =
      insertWave k A v (fun i => d i * t i) z := by
  unfold insertWave
  rw [smul_comm (cis _) (∏ i ∈ A, d i), smul_smul, Finset.prod_mul_distrib,
    mul_comm (∏ i ∈ A, t i)]

/-- Scaling the input modes is equivalent to scaling their coefficient variables
at every stage of the tree recursion. -/
theorem partialTree_diagonal (c : Constants) (k : ι → Four) (u : ι → Mode)
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (j : ℕ) (t : ι → ℝ) :
    partialTree c k (fun i => d i • u i) j t =
      partialTree c k u j (fun i => d i * t i) := by
  induction j generalizing t with
  | zero =>
    funext z
    simp only [partialTree]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Finset.prod_singleton] using insertWave_diagonal k {i} (u i) d t z
  | succ j ih =>
    have hEuler : euler c ∘ partialTree c k (fun i => d i • u i) j =
        fun q => (euler c ∘ partialTree c k u j) (fun i => d i * q i) :=
      funext fun q => congrArg (euler c) (ih q)
    funext z
    simp only [partialTree, ih t, hEuler]
    refine congrArg (fun w : Mode => partialTree c k u j (fun i => d i * t i) z + w) ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [coefficient_diagonal A (euler c ∘ partialTree c k u j) d hd, deDonder_real_smul]
    exact insertWave_diagonal k A _ d t z

/-- The tree amplitude acquires one factor for each scaled external mode. -/
theorem tree_diagonal (c : Constants) (k : ι → Four) (u : ι → Mode)
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    tree c k (fun i => d i • u i) = (∏ i, d i) • tree c k u := by
  unfold tree
  simp only [Function.comp_def, partialTree_diagonal c k u d hd]
  exact coefficient_diagonal Finset.univ (lagrangian c ∘ partialTree c k u (Fintype.card ι - 3)) d hd

end QG.Scalar.Scattering
