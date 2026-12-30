import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Endpoint control for the real differentiated zonal equation. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

/-- The amplitude of a real solution of the differentiated Legendre
equation is bounded by its endpoint amplitudes. Apply the monotone
energy separately on the negative and positive halves. -/
theorem areaZonalEnergy_endpoint {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    {a lam : ℝ} (ha : 1 ≤ a) (hlam : 0 < lam)
    (hODE : ∀ x ∈ Icc (-1 : ℝ) 1,
      (1-x^2) * deriv (deriv y) x - a*x*deriv y x + lam*y x = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |y x| ≤ max |y (-1)| |y 1| := by
  let E (x : ℝ) := (y x)^2 + (1-x^2)/lam * (deriv y x)^2
  have hd₁ (t : ℝ) : HasDerivAt y (deriv y t) t := (hy.differentiable (by norm_num) t).hasDerivAt
  have hy₁ : ContDiff ℝ 1 (deriv y) := ContDiff.deriv' (n := 1) hy
  have hd₂ (t : ℝ) : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    (hy₁.differentiable one_ne_zero t).hasDerivAt
  have hDiff (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      HasDerivAt E (((2*a-2)*t/lam)*(deriv y t)^2) t := by
    have hW : HasDerivAt (fun x : ℝ => (1-x^2)/lam) (-2*t/lam) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).div_const lam using 1
      ring
    have hd := ((hd₁ t).pow 2).add (hW.fun_mul ((hd₂ t).pow 2))
    convert hd using 1
    simp only [Pi.pow_apply]
    field_simp
    linear_combination -2 * deriv y t * hODE t ht
  have hEcont : Continuous E := by fun_prop
  have hSq : |y x|^2 ≤ E x := by
    rw [sq_abs]
    have hx2 : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hx2) hlam.le) (sq_nonneg _))
  by_cases hx0 : 0 ≤ x
  · have hMono : MonotoneOn E (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hEcont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hDiff t ⟨by linarith [ht.1],ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hDiff t ⟨by linarith [ht.1],ht.2.le⟩).deriv]
        exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) ht.1.le) hlam.le) (sq_nonneg _)
    have hEnd : E 1 = |y 1|^2 := by simp [E, sq_abs]
    have h := hSq.trans ((hMono ⟨hx0,hx.2⟩ (by norm_num) hx.2).trans_eq hEnd)
    exact (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (abs_nonneg _) h).trans (le_max_right _ _)
  · have hAnti : AntitoneOn E (Icc (-1) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) hEcont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hDiff t ⟨ht.1.le,by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hDiff t ⟨ht.1.le,by linarith [ht.2]⟩).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht.2.le) hlam.le)
          (sq_nonneg _)
    have hEnd : E (-1) = |y (-1)|^2 := by simp [E, sq_abs]
    have h := hSq.trans ((hAnti (by norm_num) ⟨hx.1,le_of_not_ge hx0⟩ hx.1).trans_eq hEnd)
    exact (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (abs_nonneg _) h).trans (le_max_left _ _)

end QG.Scalar.Laboratory
