import QG.Scalar.BlackHoles.Binding.Pressure.PressurePass

/-! The operator step of the pressure prebound. The localization is applied
to the original input density and the small norm is tested on the complement
of the supplied right singular subspace. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Binding

open QG.ScalarModel

private theorem op_apply_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) {b : ℝ} (hA : ‖A‖ ≤ b) (v : E) :
    ‖A v‖ ≤ b * ‖v‖ := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))

/-- The pressure prebound on a unit vector, including any retained reference.
The first applied error compares analysis maps. The next controls the exterior
effect on the unknown state. The last two rely on operator norms. -/
theorem pressure_localization_vector {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K K₀ : E →L[ℂ] F) (J P L D : E →L[ℂ] E) (v : E) (hv : ‖v‖ = 1)
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J = K₀)
    (hP : ‖P‖ ≤ 1) (hL : ‖L‖ ≤ 1)
    {a b c d : ℝ} (hreplace : ‖(K - K₀) v‖ ≤ a) (hexterior : ‖v - L v‖ ≤ b)
    (hspace : ‖(J - P).comp L‖ ≤ c)
    (hsingular : ‖(K₀.comp (P.comp L)).comp (1 - D)‖ ≤ d) :
    ‖K v‖ ≤ b + ‖D v‖ + (a + c + d) := by
  let A := K₀.comp (P.comp L)
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound A zero_le_one
    intro z
    exact (op_apply_norm_le K₀ hK₀ (P (L z))).trans (by
      simpa only [one_mul] using (op_apply_norm_le P hP (L z)).trans (by
        simpa only [one_mul] using op_apply_norm_le L hL z))
  have hdiff : K₀ (L v) - A v = K₀ (((J - P).comp L) v) := by
    have hJL : K₀ (J (L v)) = K₀ (L v) := congrArg (fun M : E →L[ℂ] F => M (L v)) hJ
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub, hJL, A]
  have hs₁ : ‖K₀ (L v) - A v‖ ≤ c := by
    rw [hdiff]
    exact (op_apply_norm_le K₀ hK₀ _).trans (by
      simpa only [one_mul, hv, mul_one] using op_apply_norm_le _ hspace v)
  have hs₂ : ‖K₀ v - K₀ (L v)‖ ≤ b := by
    rw [← map_sub]
    exact (op_apply_norm_le K₀ hK₀ _).trans (by simpa only [one_mul] using hexterior)
  have hs₃ : ‖A v - A (D v)‖ ≤ d := by
    have h := op_apply_norm_le ((K₀.comp (P.comp L)).comp (1 - D)) hsingular v
    simpa only [hv, mul_one, ContinuousLinearMap.comp_apply, sub_apply,
      one_apply_eq_self, map_sub, A] using h
  have hs₄ : ‖A (D v)‖ ≤ ‖D v‖ := by
    simpa only [one_mul] using op_apply_norm_le A hA (D v)
  have h₁ := norm_le_norm_sub_add (K v) (K₀ v)
  have h₂ := norm_le_norm_sub_add (K₀ v) (K₀ (L v))
  have h₃ := norm_le_norm_sub_add (K₀ (L v)) (A v)
  have h₄ := norm_le_norm_sub_add (A v) (A (D v))
  change ‖K v - K₀ v‖ ≤ a at hreplace
  linarith

@[simp] private theorem referenceOp_sub {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A B : E →L[ℂ] F) (ι : Type*) :
    referenceOp (A - B) ι = referenceOp A ι - referenceOp B ι := by
  ext v i
  rfl

@[simp] private theorem referenceOp_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ι : Type*) : referenceOp (1 : E →L[ℂ] E) ι = 1 := by
  ext v i
  rfl

@[simp] private theorem referenceOp_comp {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : F →L[ℂ] G) (B : E →L[ℂ] F) (ι : Type*) :
    referenceOp (A.comp B) ι = (referenceOp A ι).comp (referenceOp B ι) := by
  ext v i
  rfl

/-- Apply the localization inequality to every normal mixture. The rank
projection reading uses the original reached density throughout. -/
theorem pressure_localization_density {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K K₀ : E →L[ℂ] F) (J P L D : E →L[ℂ] E) (ρ : Density E)
    (hK₀ : ‖K₀‖ ≤ 1) (hJ : K₀.comp J = K₀)
    (hP : ‖P‖ ≤ 1) (hL : ‖L‖ ≤ 1) (hD : IsStarProjection D)
    {a b c d : ℝ}
    (hreplace : Real.sqrt (ρ.read ((K - K₀).adjoint.comp (K - K₀))).re ≤ a)
    (hexterior : Real.sqrt (ρ.read ((1 - L).adjoint.comp (1 - L))).re ≤ b)
    (hspace : ‖(J - P).comp L‖ ≤ c)
    (hsingular : ‖(K₀.comp (P.comp L)).comp (1 - D)‖ ≤ d) :
    Real.sqrt (ρ.read (K.adjoint.comp K)).re ≤ b + Real.sqrt (ρ.read D).re + (a + c + d) := by
  let v := densityReference ρ
  have hJ' := congrArg (fun A : E →L[ℂ] F => referenceOp A ℕ) hJ
  rw [referenceOp_comp] at hJ'
  have hr : D.adjoint.comp D = D := by
    rw [hD.isSelfAdjoint.adjoint_eq]
    exact hD.isIdempotentElem.eq
  have he := density_effect_norm_sq ρ D
  rw [hr] at he
  rw [density_effect_norm_sq, he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  apply pressure_localization_vector (referenceOp K ℕ) (referenceOp K₀ ℕ)
    (referenceOp J ℕ) (referenceOp P ℕ) (referenceOp L ℕ) (referenceOp D ℕ) v
    (densityReference_norm ρ) ((referenceOp_norm_le K₀ ℕ).trans hK₀) hJ'
    ((referenceOp_norm_le P ℕ).trans hP) ((referenceOp_norm_le L ℕ).trans hL)
  · rwa [density_effect_norm_sq, Real.sqrt_sq (norm_nonneg _), referenceOp_sub] at hreplace
  · rwa [density_effect_norm_sq, Real.sqrt_sq (norm_nonneg _), referenceOp_sub, referenceOp_one,
      sub_apply, one_apply_eq_self] at hexterior
  · simpa only [referenceOp_comp, referenceOp_sub] using
      (referenceOp_norm_le ((J - P).comp L) ℕ).trans hspace
  · simpa only [referenceOp_comp, referenceOp_sub, referenceOp_one] using
      (referenceOp_norm_le _ ℕ).trans hsingular

end QG.Scalar.Binding
