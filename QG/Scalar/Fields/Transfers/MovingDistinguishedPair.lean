import QG.Scalar.Fields.Transfers.MovingDistinguishedTransfer

/-! The two-ended form of the exact midpoint transfer. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

/-- Pairing with the outgoing removed wave costs its exact square-integral
norm, as does the translated incoming wave. The active soft majorant
contributes one factor and the spectator measure contributes none. -/
theorem movingDistinguished_pair_bound (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ}
    {u : A × (Space3 × X) → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν))
    (hu : MemLp u 2 (μ.prod (volume.prod ρ))) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    let w := movingDistinguishedTransfer ν q K v
    Integrable (fun p => conj (u p) * w p) (μ.prod (volume.prod ρ)) ∧
      ‖∫ p, conj (u p) * w p ∂μ.prod (volume.prod ρ)‖ ≤
        Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν) *
        (Real.sqrt (∫ p, ‖u p‖^2 ∂μ.prod (volume.prod ρ)) *
          Real.sqrt (∫ p, ‖v p‖^2 ∂ν.prod (volume.prod ρ))) := by
  intro w
  obtain ⟨hw,hBound⟩ := movingDistinguished_transfer_bound μ ν ρ hq hK hD hv hMajor
  refine ⟨hu.star.integrable_mul hw, ?_⟩
  have h₀ := regularIntegralMul_le_sqrt hu.norm hw.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hD₀ : 0 ≤ ∫ p, ‖D p‖^2 ∂μ.prod ν := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ ∫ p, ‖conj (u p) * w p‖ ∂μ.prod (volume.prod ρ) := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ p, ‖u p‖^2 ∂μ.prod (volume.prod ρ)) *
          Real.sqrt (∫ p, ‖w p‖^2 ∂μ.prod (volume.prod ρ)) := by
      simpa only [norm_mul,Complex.norm_conj] using h₀
    _ ≤ _ := by
      rw [mul_left_comm, ← Real.sqrt_mul hD₀]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBound) (Real.sqrt_nonneg _)

private theorem movingDistinguished_sum_bound {t : ℕ → ℂ} {a b : ℕ → ℝ} {C A B : ℝ}
    (hC : 0 ≤ C) (ha₀ : ∀ n, 0 ≤ a n) (hb₀ : ∀ n, 0 ≤ b n)
    (ha : HasSum a A) (hb : HasSum b B)
    (h : ∀ n, ‖t n‖ ≤ C * (Real.sqrt (a n) * Real.sqrt (b n))) :
    Summable (fun n => ‖t n‖) ∧ ‖∑' n, t n‖ ≤ C * (Real.sqrt A * Real.sqrt B) := by
  have hs (s : Finset ℕ) : (∑ n ∈ s, ‖t n‖) ≤ C * (Real.sqrt A * Real.sqrt B) := calc
    _ ≤ ∑ n ∈ s, C * (Real.sqrt (a n) * Real.sqrt (b n)) := Finset.sum_le_sum fun n _ => h n
    _ ≤ C * (Real.sqrt (∑ n ∈ s, a n) * Real.sqrt (∑ n ∈ s, b n)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s ha₀ hb₀) hC
    _ ≤ _ := by
      gcongr
      · exact ha.tsum_eq ▸ ha.summable.sum_le_tsum s (fun n _ => ha₀ n)
      · exact hb.tsum_eq ▸ hb.summable.sum_le_tsum s (fun n _ => hb₀ n)
  have hsum := summable_of_sum_le (fun n => norm_nonneg (t n)) hs
  exact ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le hs)⟩

end QG.Scalar.Fields
