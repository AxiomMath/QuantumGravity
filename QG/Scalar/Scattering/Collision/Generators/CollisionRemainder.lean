import QG.Scalar.Scattering.Collision.Generators.CollisionUnitary
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition

theorem collisionUnitary_deriv {c : Constants} {x : Realized c} {a b : x.H.E}
    (hab : Graph x.K.operator a b) (t : ℝ) :
    HasDerivAt (fun s : ℝ => collisionUnitary x s a) (Complex.I • collisionUnitary x t b) t := by
  let U := collisionUnitary x
  have hU (s : ℝ) (v : x.H.E) : U s v = x.K.bounded (wave s) v := rfl
  have h := ((stoneOfGroup x.K hU).2 a b).mpr hab
  have hs := h.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hm := (((unitaryOp (U t)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hs
  have he (s : ℝ) : U t (U (s - t) a) = U s a := by
    exact (collision_add x t (s - t) a).trans (by rw [show t + (s - t) = s by ring]; rfl)
  simp only [one_smul] at hm
  change HasDerivAt (fun s : ℝ => U t (U (s - t) a)) (U t (Complex.I • b)) t at hm
  simpa only [he, map_smul] using hm

/-- The first-order collision remainder uses one generator image on each side. -/
theorem collision_remainder_le {c : Constants} {x : Realized c} {u v y z : x.H.E}
    (hu : Graph x.K.operator u y) (hv : Graph x.K.operator v z) :
    ‖(⟪v, collision x 1 u⟫_ℂ - ⟪v, u⟫_ℂ) / Complex.I - ⟪v, y⟫_ℂ‖ ≤ ‖y‖ * ‖z‖ := by
  let U := collisionUnitary x
  have hzero (a : x.H.E) : U 0 a = a := by
    change x.K.bounded (wave 0) a = a
    rw [waveZero, boundedOne]
  have hadd (s t : ℝ) (a : x.H.E) : U s (U t a) = U (s + t) a := collision_add x s t a
  have hmove (t : ℝ) (a b : x.H.E) : ⟪a, U t b⟫_ℂ = ⟪U (-t) a, b⟫_ℂ := by
    symm
    rw [← (U t).inner_map_map (U (-t) a) b, hadd, add_neg_cancel, hzero]
  have hdisp (t : ℝ) : ‖U t v - v‖ ≤ ‖z‖ * ‖t‖ := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (f := fun r : ℝ => U r v) (C := ‖z‖)
      (fun r _ => (collisionUnitary_deriv hv r).differentiableAt)
      (fun r _ => by rw [(collisionUnitary_deriv hv r).deriv, norm_smul, Complex.norm_I,
        one_mul, LinearIsometryEquiv.norm_map])
      (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    simpa only [hzero, sub_zero] using h
  let F (t : ℝ) := ⟪v, U t u⟫_ℂ - ⟪v, u⟫_ℂ - (t : ℂ) * (Complex.I * ⟪v, y⟫_ℂ)
  have hF (t : ℝ) :
      HasDerivAt F (Complex.I * ⟪U (-t) v - v, y⟫_ℂ) t := by
    have hi := (hasDerivAt_const t v).inner ℂ (collisionUnitary_deriv hu t)
    have ht := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Complex.I * ⟪v, y⟫_ℂ)
    rw [inner_sub_left, ← hmove, mul_sub]
    change HasDerivAt ((fun s : ℝ => ⟪v, U s u⟫_ℂ - ⟪v, u⟫_ℂ) -
      fun s : ℝ => (s : ℂ) * (Complex.I * ⟪v, y⟫_ℂ)) _ t
    simpa only [inner_zero_left, add_zero, inner_smul_right, Complex.ofRealCLM_apply,
      Complex.ofReal_one, one_mul] using (hi.sub_const ⟪v, u⟫_ℂ).sub ht
  have hrem : ‖F 1 - F 0‖ ≤ ‖y‖ * ‖z‖ := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hF t).hasDerivWithinAt)
    intro t ht
    rw [norm_mul, Complex.norm_I, one_mul]
    calc
      _ ≤ ‖U (-t) v - v‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖z‖ := by
        rw [mul_comm ‖y‖ ‖z‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine (hdisp (-t)).trans ?_
        rw [norm_neg, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le
  have hF0 : F 0 = 0 := by simp [F, hzero]
  have hF1 : F 1 = ⟪v, collision x 1 u⟫_ℂ - ⟪v, u⟫_ℂ -
      Complex.I * ⟪v, y⟫_ℂ := by
    simp [F, U]
  rw [hF0, sub_zero, hF1] at hrem
  rw [show (⟪v, collision x 1 u⟫_ℂ - ⟪v, u⟫_ℂ) / Complex.I - ⟪v, y⟫_ℂ =
      (⟪v, collision x 1 u⟫_ℂ - ⟪v, u⟫_ℂ - Complex.I * ⟪v, y⟫_ℂ) / Complex.I by
        field_simp [Complex.I_ne_zero],
    norm_div, Complex.norm_I, div_one]
  exact hrem

end QG.Scalar.Scattering
