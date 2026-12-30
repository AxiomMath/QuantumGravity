import Mathlib.Topology.Algebra.MvPolynomial
import QG.Scalar.Scattering.Trees.Vertices.JetTreeClearing

/-! Polynomial growth in the largest internal inverse transfer for the
canonical finite action tree. -/

noncomputable section
open Set MvPolynomial
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private inductive ClearedTreeVariable (ι : Type)
  | scale
  | momentum (A : Finset ι) (i : Index)
  | propagator (A : Finset ι)
  | tensor (a : ι) (i j : Index)
  | scalar (a : ι)

private def clearedTreePolynomial (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) : MvPolynomial (ClearedTreeVariable ι) ℂ :=
  jetClearedTree (X .scale) (C (c.vertex : ℂ)) (C (2 / (c.vertex : ℂ)^2)) (C ((2 : ℂ)⁻¹)) 1
    (fun A i => X (.momentum A i)) (fun A => X (.propagator A))
    (fun a => (Matrix.of fun i j => X (.tensor a i j), X (.scalar a)))

private def assignClearedTree (k : ι → Four) (u : ι → Mode) (a : ℝ) :
    ClearedTreeVariable ι → ℂ
  | .scale => a
  | .momentum A i => derivativeMultiplier k A i
  | .propagator A => if A ∈ internal ι then ((a * (squareMass k A)⁻¹ : ℝ) : ℂ) else 0
  | .tensor b i j => (a : ℂ) * (u b).1 i j
  | .scalar b => (a : ℂ) * (u b).2

private theorem eval_clearedTreePolynomial (c : Constants) (k : ι → Four)
    (u : ι → Mode) (a : ℝ) :
    eval (assignClearedTree k u a) (clearedTreePolynomial ι c) =
      (a : ℂ) ^ ((Fintype.card ι - 3 + 1) * Fintype.card ι) * tree c k u := by
  simp only [clearedTreePolynomial, map_jetClearedTree, eval_X, eval_C, map_one, assignClearedTree]
  have hmode (b : ι) :
      jetModeMap (eval (assignClearedTree k u a)) (Matrix.of fun i j => X (.tensor b i j),
          X (.scalar b)) = (a : ℂ) • u b := by
    refine Prod.ext (Matrix.ext fun i j => ?_) ?_
    · change eval (assignClearedTree k u a) (X (.tensor b i j)) = (a : ℂ) * (u b).1 i j
      rw [eval_X]
      rfl
    · change eval (assignClearedTree k u a) (X (.scalar b)) = (a : ℂ) * (u b).2
      rw [eval_X]
      rfl
  simp_rw [hmode]
  have he := jetClearedTree_eq (a : ℂ) (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
    (derivativeMultiplier k)
    (fun B => if B ∈ internal ι then ((a * (squareMass k B)⁻¹ : ℝ) : ℂ) else 0)
    (fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)) u
    (fun B hB => by rw [ite_eq_left hB, Complex.ofReal_mul])
  rw [← pow_mul, ← tree_eq_jetTree] at he
  exact he

/-- The normalized tree is bounded by a polynomial in a common upper
bound for the internal inverse transfers. Derivative and mode bounds are
uniform over all fixed-arity coefficient inputs. -/
theorem exists_norm_tree_le_of_internal_inverse (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) (C D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ι → Four) (u : ι → Mode) (L : ℝ), 1 ≤ L →
      (∀ A i, ‖derivativeMultiplier k A i‖ ≤ C) →
      (∀ a i j, ‖(u a).1 i j‖ ≤ D) → (∀ a, ‖(u a).2‖ ≤ D) →
      (∀ A ∈ internal ι, |(squareMass k A)⁻¹| ≤ L) →
      ‖tree c k u‖ ≤ K * L ^ ((Fintype.card ι - 3 + 1) * Fintype.card ι) := by
  let R := max (max C D) 1
  let S : Set (ClearedTreeVariable ι → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall 0 R)
  let P := clearedTreePolynomial ι c
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hS.bddAbove_image (MvPolynomial.continuous_eval P).norm.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun k u L hL hd ht hs hp => ?_⟩
  let a : ℝ := L⁻¹
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ha : 0 < a := inv_pos.mpr hL₀
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hL
  have hassign : assignClearedTree k u a ∈ S := by
    intro ξ _
    rw [Metric.mem_closedBall, dist_zero_right]
    cases ξ with
    | scale =>
      simpa only [assignClearedTree, Complex.norm_real, Real.norm_of_nonneg ha.le] using
        ha₁.trans (le_max_right (max C D) 1)
    | momentum A i =>
      exact (hd A i).trans ((le_max_left C D).trans (le_max_left _ 1))
    | propagator A =>
      dsimp only [assignClearedTree]
      split
      · rename_i hA
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.le]
        calc
          a * |(squareMass k A)⁻¹| ≤ a * L := mul_le_mul_of_nonneg_left (hp A hA) ha.le
          _ = 1 := inv_mul_cancel₀ hL₀.ne'
          _ ≤ R := le_max_right _ _
      · simp only [norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
    | tensor b i j =>
      simp only [assignClearedTree, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact (mul_le_mul ha₁ (ht b i j) (norm_nonneg _) zero_le_one).trans (by
        rw [one_mul]
        exact (le_max_right C D).trans (le_max_left _ 1))
    | scalar b =>
      simp only [assignClearedTree, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact (mul_le_mul ha₁ (hs b) (norm_nonneg _) zero_le_one).trans (by
        rw [one_mul]
        exact (le_max_right C D).trans (le_max_left _ 1))
  have hnorm : ‖eval (assignClearedTree k u a) P‖ ≤ max K 0 :=
    (hK (mem_image_of_mem _ hassign)).trans (le_max_left _ _)
  have hnorm' := hnorm
  dsimp only [P] at hnorm'
  rw [eval_clearedTreePolynomial, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha.le, show a = L⁻¹ from rfl, inv_pow] at hnorm'
  simpa only [← div_eq_inv_mul, div_le_iff₀ (pow_pos hL₀ _)] using hnorm'

end QG.Scalar.Scattering
