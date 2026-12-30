import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder

/-! A strong second-order remainder on the domain of the squared
comparison generator. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

/-- One generator application bounds the full strong displacement along
the comparison group. -/
theorem collision_displacement_le {c : Constants} {x : Realized c} {u y : x.H.E}
    (hu : Graph x.K.operator u y) (t : ℝ) :
    ‖collision x t u - u‖ ≤ ‖y‖ * ‖t‖ := by
  let U := collisionUnitary x
  have hzero : U 0 u = u := by
    change x.K.bounded (wave 0) u = u
    rw [waveZero, boundedOne]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (f := fun r : ℝ => U r u) (C := ‖y‖)
    (fun r _ => (collisionUnitary_deriv hu r).differentiableAt)
    (fun r _ => by rw [(collisionUnitary_deriv hu r).deriv, norm_smul,
      Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [hzero, sub_zero, U, collisionUnitary_apply] using h

/-- The strong first-order remainder at comparison time one is bounded
by the norm of the second generator image. -/
theorem collision_strong_remainder_le {c : Constants} {x : Realized c} {u y z : x.H.E}
    (hu : Graph x.K.operator u y) (hy : Graph x.K.operator y z) :
    ‖collision x 1 u - u - Complex.I • y‖ ≤ ‖z‖ := by
  let U := collisionUnitary x
  have hzero : U 0 u = u := by
    change x.K.bounded (wave 0) u = u
    rw [waveZero, boundedOne]
  let F (t : ℝ) := U t u - u - t • (Complex.I • y)
  have hF (t : ℝ) : HasDerivAt F (Complex.I • (U t y - y)) t := by
    rw [smul_sub]
    have ht := (hasDerivAt_id' t).smul_const (Complex.I • y)
    change HasDerivAt ((fun s => U s u - u) - fun s => s • (Complex.I • y)) _ t
    simpa only [one_smul] using ((collisionUnitary_deriv hu t).sub_const u).sub ht
  have hrem : ‖F 1 - F 0‖ ≤ ‖z‖ := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hF t).hasDerivWithinAt)
    intro t ht
    rw [norm_smul, Complex.norm_I, one_mul]
    calc
      _ ≤ ‖z‖ * ‖t‖ := collision_displacement_le hy t
      _ ≤ ‖z‖ := by
        rw [Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le
  have hF0 : F 0 = 0 := by simp only [F, hzero, sub_self, zero_smul]
  rw [hF0, sub_zero] at hrem
  simpa only [F, one_smul, U, collisionUnitary_apply] using hrem

end QG.Scalar.Scattering
