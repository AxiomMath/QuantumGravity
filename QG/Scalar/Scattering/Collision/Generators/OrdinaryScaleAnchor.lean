import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable

/-! Changing the base mass of an ordinary logarithmic dilation. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

/-- The absolute rest dilation is a relative logarithmic dilation around
any positive base mass. The prefactor accounts for the transported
coarea and occupation normalization. -/
theorem ordinaryScale_eq_relative (A : CollisionData) (c : Constants)
    (d r s : ℕ) (y anchor : ℝ) (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    ordinaryScale c A d y r s p q i j =
      (Real.exp (((d : ℝ)-4)*anchor) : ℂ) *
        ordinaryScale c A d (y-anchor) r s (Real.exp anchor • p) (Real.exp anchor • q) i j := by
  by_cases hd : r+s = d
  · have he : Real.exp (y-anchor) * Real.exp anchor = Real.exp y := by
      rw [← Real.exp_add, sub_add_cancel]
    have hm : Real.exp (((d : ℝ)-4)*anchor) * Real.exp (((d : ℝ)-4)*(y-anchor)) =
        Real.exp (((d : ℝ)-4)*y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [ordinaryScale, ite_eq_left hd, smul_smul, he, ← mul_assoc, ← Complex.ofReal_mul, hm]
  · simp [ordinaryScale, hd]

/-- Each logarithmic derivative has the same exact base-mass conversion.
Thus one may apply the relative-dilation bounds on a unit interval
centered at any fixed physical mass. -/
theorem ordinaryScaleDerivative_eq_relative (A : CollisionData) (c : Constants)
    (d k r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (y anchor : ℝ)
    (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    ordinaryScaleDerivative c A d k y r s p q i j =
      (Real.exp (((d : ℝ)-4)*anchor) : ℂ) *
        ordinaryScaleDerivative c A d k (y-anchor) r s
          (Real.exp anchor • p) (Real.exp anchor • q) i j := by
  let U : ℂ := Real.exp (((d : ℝ)-4)*anchor)
  let F (t : ℝ) := ordinaryScale c A d t r s (Real.exp anchor • p) (Real.exp anchor • q) i j
  have hF : ContDiff ℝ k F := contDiff_ordinaryScale_entry A c d k hr hs _ _ i j
  have hShift : ContDiff ℝ k (fun x => F (x-anchor)) :=
    hF.comp (contDiff_id.sub contDiff_const)
  have he (y : ℝ) : ordinaryScale c A d y r s p q i j = U * F (y-anchor) :=
    ordinaryScale_eq_relative A c d r s y anchor p q i j
  simp only [ordinaryScaleDerivative, he]
  rw [iteratedDeriv_const_mul U hShift.contDiffAt]
  have h := congrFun
    (iteratedDeriv_comp_sub_const (n := k) (f := F) (s := anchor)) y
  exact congrArg (U * ·) h

end QG.Scalar.Scattering
