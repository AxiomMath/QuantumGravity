import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Trees.Vertices.TreeScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-! Pointwise logarithmic dilation of an ordinary conserving kernel. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {r s : ℕ}

/-- Along dilation the dimensionless mass changes exponentially and the
internal transfer ratios in the window are fixed. -/
def ordinaryDilationWindow (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
    (t : ℝ) : ℝ :=
  let m := invariantMass (total p)
  let z := c.vertex * m
  let ℓ := 1 + Real.log (1/z)
  A.zeta (Real.exp t * (z / A.R (r+s))) *
    ∏ B ∈ internal (PairIndex r s),
      A.χ ((ℓ-t) * (|squareMass (signedLegs p q) B| / m^2))

theorem ordinaryWindow_dilate_eq (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (hm : 0 < invariantMass (total p)) (t : ℝ) :
    ordinaryWindow A c (Real.exp t • p) (Real.exp t • q) = ordinaryDilationWindow A c p q t := by
  let m := invariantMass (total p)
  let z := c.vertex * m
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have ht := Real.exp_pos t
  have hlog : 1 + Real.log (1 / (c.vertex * (Real.exp t * m))) =
      (1 + Real.log (1/z)) - t := by
    rw [show c.vertex * (Real.exp t * m) = Real.exp t * z by dsimp [z]; ring,
      one_div, Real.log_inv, Real.log_mul ht.ne' hz.ne', Real.log_exp, one_div, Real.log_inv]
    ring
  unfold ordinaryWindow ordinaryDilationWindow
  dsimp only
  rw [total_smul _ ht.le, invariantMass_smul _ ht.le, signedLegs_smul _ ht.le]
  congr 1
  · congr 1
    rw [← mul_div_assoc]
    congr 1
    change c.vertex * (Real.exp t * m) = Real.exp t * z
    dsimp [z]
    ring
  · refine Finset.prod_congr rfl fun B _ => ?_
    rw [hlog, mul_div_assoc]
    congr 2
    rw [squareMass_smul, abs_mul, abs_of_nonneg (sq_nonneg (Real.exp t)), mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

theorem ordinaryScale_eq_dilation (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) (hm : 0 < invariantMass (total p)) (t : ℝ) :
    ordinaryScale c A (r+s) t r s p q i j =
      ((Real.exp (((r+s : ℕ) - (2 : ℝ))*t) * ordinaryDilationWindow A c p q t : ℝ) : ℂ) *
        (treeEntry c p q i j / Real.sqrt (s.factorial * r.factorial : ℝ)) := by
  simp only [ordinaryScale, ite_true, ordinaryBlock, ordinaryWindow_dilate_eq A c p q hm t,
    treeEntry_dilate c _ (Real.exp_pos t), Complex.real_smul, Complex.ofReal_mul]
  rw [← Real.exp_nat_mul]
  have he : Real.exp (((r+s : ℕ) - (4 : ℝ))*t) * Real.exp (2*t) =
      Real.exp (((r+s : ℕ) - (2 : ℝ))*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he, Complex.ofReal_mul]
  push_cast
  ring

theorem contDiff_ordinaryDilationWindow (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (k : ℕ) : ContDiff ℝ k (ordinaryDilationWindow A c p q) := by
  unfold ordinaryDilationWindow CollisionData.zeta
  dsimp only
  apply ContDiff.mul
  · apply ContDiff.sub contDiff_const
    exact (A.smooth k).comp (by fun_prop)
  · apply contDiff_prod
    intro B _
    exact (A.smooth k).comp (by fun_prop)

/-- At every fixed active momentum tuple, even zero mass, the logarithmic
dilation is smooth in its scalar dilation parameter for the active arities. -/
theorem contDiff_ordinaryScale_entry (A : CollisionData) (c : Constants) (d k : ℕ)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    ContDiff ℝ k (fun t => ordinaryScale c A d t r s p q i j) := by
  by_cases hd : r+s = d
  · subst d
    by_cases hm : 0 < invariantMass (total p)
    · simp only [ordinaryScale_eq_dilation A c p q i j hm]
      apply ContDiff.mul _ contDiff_const
      exact Complex.ofRealCLM.contDiff.comp
        ((by fun_prop : ContDiff ℝ k (fun t : ℝ => Real.exp (((r+s : ℕ) - (2 : ℝ))*t))).mul
          (contDiff_ordinaryDilationWindow A c p q k))
    · have hz (t : ℝ) : ordinaryWindow A c (Real.exp t • p) (Real.exp t • q) = 0 := by
        by_contra hw
        have h := ordinaryWindow_mass_pos A c hr hs _ _ hw
        rw [total_smul _ (Real.exp_pos t).le, invariantMass_smul _ (Real.exp_pos t).le] at h
        exact hm (pos_of_mul_pos_right h (Real.exp_nonneg t))
      simpa only [ordinaryScale, ite_true, ordinaryBlock, hz, Complex.ofReal_zero,
        zero_mul, zero_div, mul_zero] using (contDiff_const (c := (0 : ℂ)) (E := ℝ) (n := k))
  · simpa only [ordinaryScale, ite_eq_right hd] using
      (contDiff_const (c := (0 : ℂ)) (E := ℝ) (n := k))

end QG.Scalar.Scattering
