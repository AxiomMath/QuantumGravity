import QG.Scalar.Laboratory.Communication.Probes.ProfileCubic
import QG.Scalar.Laboratory.Communication.Probes.ProfilePositive

/-! Polarize the derivative with eight normalized spatial profiles.
The two temporal profiles are shared by every term. -/

noncomputable section

open LineDeriv

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The choices precede the coefficient space, width, metric, cut index
and physical input. In particular, the coefficients do not grow with the
inverse radius of the two inner probes. -/
theorem profile_weights (R : Smoothing) (e : Space3) :
    ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing), (∀ k, (P k).f = R.f) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E),
        profileVariation L R.u (-(lineDerivOp e R.u)) =
          ∑ k, a k • L (P k).u (P k).u (P k).u := by
  have hs := profile_translation_deriv_support R.u e
  obtain ⟨p,q,b,d,hp,hq,he⟩ := profile_signed (lineDerivOp e R.u)
    (R.space.2.1.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans R.space.2.2.1)
  obtain ⟨hp₁,hp₂⟩ := profile_convex R.space hp
  obtain ⟨hq₁,hq₂⟩ := profile_convex R.space hq
  let withU (u : Test) (h : unitBump u 1 0) : Smoothing := { R with u := u, space := h }
  let P : Fin 8 → Smoothing := ![withU _ hp₁, withU _ hp₂, R, withU p hp,
    withU _ hq₁, withU _ hq₂, R, withU q hq]
  let a : Fin 8 → ℝ := ![-b*16, b*(27/2), b*(3/2), -b*2,
    -d*16, d*(27/2), d*(3/2), -d*2]
  refine ⟨a, P, fun k => ?_, ?_⟩
  · fin_cases k <;> rfl
  intro E _ _ L
  have hv : -(lineDerivOp e R.u) = (-b) • p + (-d) • q := by
    rw [he, neg_smul, neg_smul, neg_add]
  rw [hv, profile_variation_add, profile_variation_positive, profile_variation_positive]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    P, a, withU, Matrix.cons_val_zero, Matrix.cons_val_succ]
  module

end QG.Scalar.Measurements.Laboratory
