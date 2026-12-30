import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalCovariance
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalSurvivor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! The covariance contraction of one summand of the translated Hessian. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

variable {Y H : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integrate a rank-one contribution in the two stochastic slots, leaving
the two undifferentiated translation profiles in Lebesgue L². This
also applies when either survivor is evaluated on a background direction. -/
theorem signedLocal_rankOne_trace_integral_le (U : H →L[ℝ] H)
    {a f g : Y → ℝ} {p q : Y → H} {C M N : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : AEStronglyMeasurable a μ) (hp : AEStronglyMeasurable p μ)
    (hq : AEStronglyMeasurable q μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hA : ∀ᵐ y ∂μ, ‖a y‖ ≤ C * (‖f y‖ * ‖g y‖))
    (hP : ∀ᵐ y ∂μ, ‖p y‖ ≤ M) (hQ : ∀ᵐ y ∂μ, ‖q y‖ ≤ N) :
    let K (y : Y) := a y * ⟪p y, signedLocalCovariance U (q y)⟫_ℝ
    Integrable K μ ∧
      ‖∫ y, K y ∂μ‖ ≤
        C * (M * N * ((2 * ‖U‖ + ‖U‖ ^ 2) / 4)) *
          (Real.sqrt (∫ y, ‖f y‖ ^ (2 : ℕ) ∂μ) *
           Real.sqrt (∫ y, ‖g y‖ ^ (2 : ℕ) ∂μ)) := by
  intro K
  refine signedLocal_survivingPair_integral_le (by positivity) hf hg
    (ha.mul (hp.inner ((signedLocalCovariance U).continuous.comp_aestronglyMeasurable hq))) ?_
  filter_upwards [hA, hP, hQ] with y ha₀ hp₀ hq₀
  have hInner : ‖⟪p y, signedLocalCovariance U (q y)⟫_ℝ‖ ≤
      M * N * ((2 * ‖U‖ + ‖U‖ ^ 2) / 4) := by
    calc
      _ ≤ ‖p y‖ * ‖signedLocalCovariance U (q y)‖ := norm_inner_le_norm _ _
      _ ≤ M * (((2 * ‖U‖ + ‖U‖ ^ 2) / 4) * N) :=
        mul_le_mul hp₀
          (((signedLocalCovariance U).le_opNorm (q y)).trans
            (mul_le_mul (signedLocalCovariance_norm_le U) hq₀ (norm_nonneg _) (by positivity)))
          (norm_nonneg _) hM
      _ = _ := by ring
  change ‖a y * ⟪p y, signedLocalCovariance U (q y)⟫_ℝ‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul ha₀ hInner (norm_nonneg _) (by positivity)).trans_eq (by ring)

end QG.Scalar.Fields
