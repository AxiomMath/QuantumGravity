import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing
import QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

/-! Unitary angular evolution on outgoing-vector columns. -/

noncomputable section
open MeasureTheory Set NormedSpace
open scoped InnerProductSpace ComplexConjugate ENNReal Interval

namespace QG.Scalar.Scattering
namespace BoundedFibreKernel

open private integrable_column from QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure X) [IsFiniteMeasure μ]

/-- A Hermitian scalar angular kernel induces a Hermitian right action on
square-integrable, Hilbert-valued columns. -/
theorem columnOperator_selfAdjoint (K : BoundedFibreKernel X)
    (hK : ∀ x y, K.value x y = conj (K.value y x)) :
    IsSelfAdjoint (K.columnOperator (H := H) μ) := by
  change (K.columnOperator (H := H) μ).adjoint = K.columnOperator μ
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg := (Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let F (z : X × X) := K.value z.2 z.1 * ⟪f z.1, g z.2⟫_ℂ
  have hF : Integrable F (μ.prod μ) := by
    refine ((hf.norm.mul_prod hg.norm).const_mul K.bound).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((K.measurable.comp measurable_swap).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd))
    · change ‖K.value z.2 z.1 * ⟪f z.1, g z.2⟫_ℂ‖ ≤ K.bound * (‖f z.1‖ * ‖g z.2‖)
      rw [norm_mul]
      exact mul_le_mul (K.entry_le _ _) (norm_inner_le_norm _ _) (norm_nonneg _) K.bound_nonneg
  calc
    ⟪K.columnOperator μ f, g⟫_ℂ = ∫ y, ∫ x, F (x,y) ∂μ ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [K.columnOperator_ae_eq μ f] with y hy
      rw [hy, actColumn, ← inner_conj_symm, ← integral_inner (integrable_column μ K hf y),
        ← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [inner_smul_right, map_mul, inner_conj_symm, F]
        rw [← hK y x]
    _ = ∫ x, ∫ y, F (x,y) ∂μ ∂μ := (integral_integral_swap hF).symm
    _ = ⟪f, K.columnOperator μ g⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [K.columnOperator_ae_eq μ g] with x hx
      rw [hx, actColumn, ← integral_inner (integrable_column μ K hg x)]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change K.value y x * ⟪f x, g y⟫_ℂ = ⟪f x, K.value y x • g y⟫_ℂ
        rw [inner_smul_right]

end BoundedFibreKernel

open private exp_time_mem_unitary exponential_intertwining_duhamel from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Signed column dressing by a bounded self-adjoint generator preserves the norm. -/
theorem norm_exp_imag_selfAdjoint_apply (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (s : ℝ) (f : H) : ‖exp (s • (Complex.I • K)) f‖ = ‖f‖ := by
  let U := exp (s • (Complex.I • K))
  have hU : star U * U = 1 := (exp_time_mem_unitary K hK s).1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  change ⟪U f, U f⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪f, (star U * U) f⟫_ℂ = _
  rw [hU, one_apply_eq_self]

/-- Variation of a bounded signed evolution costs the elapsed time and the
operator norm of the generator difference. -/
theorem norm_exp_imag_selfAdjoint_sub_le (K J : H →L[ℂ] H)
    (hK : IsSelfAdjoint K) (hJ : IsSelfAdjoint J) (s : ℝ) :
    ‖exp (s • (Complex.I • K)) - exp (s • (Complex.I • J))‖ ≤ |s| * ‖K - J‖ := by
  have h := exponential_intertwining_duhamel (Complex.I • J) (Complex.I • K) 1 s
  simp only [one_mul, mul_one, ← smul_sub] at h
  rw [h]
  have hbound (t : ℝ) :
      ‖exp ((s - t) • (Complex.I • J)) * (Complex.I • (K-J)) *
        exp (t • (Complex.I • K))‖ ≤ ‖K-J‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (exp_time_mem_unitary K hK t),
      CStarRing.norm_mem_unitary_mul _ (exp_time_mem_unitary J hJ (s-t)),
      norm_smul, Complex.norm_I, one_mul]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hbound t)).trans_eq
    (by rw [sub_zero, mul_comm])

end

end QG.Scalar.Scattering
