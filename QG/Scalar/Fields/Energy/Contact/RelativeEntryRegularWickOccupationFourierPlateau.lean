import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

/-! Exact action of an averaging plateau on an integrable transfer kernel. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

open private countConjugation countAverage_integrable from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

/-- An integrable matrix-element kernel with the stated input-to-output
phase acquires the Fourier multiplier of the averaging weight. The
matrix element is preserved if that multiplier is one on its support. -/
theorem relativeEntry_wickOccupation_averagePlateau {H : Hilbert} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] (A : Spectrum H) (w : ℝ) (T : Op H) (u v : H.E)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) {ξ : X → ℂ} (hξ : Integrable ξ μ)
    {δ : X → ℝ} (hδ : Measurable δ)
    (hKernel : ∀ t, ⟪u, A.bounded (wave (t/w)) (T (A.bounded (wave (-t/w)) v))⟫_ℂ =
      ∫ x, ξ x * wave (t/w) (δ x) ∂μ)
    (hFlat : ∀ᵐ x ∂μ, ξ x ≠ 0 → (∫ t, ψ t * wave (t/w) (δ x)) = 1) :
    ⟪u, relativeEntry_countAverage A w T hψ v⟫_ℂ = ∫ x, ξ x ∂μ := by
  let f (p : ℝ × X) := ψ p.1 * ξ p.2 * wave (p.1/w) (δ p.2)
  have hWave (p : ℝ × X) : ‖wave (p.1/w) (δ p.2)‖ = 1 := waveNorm _ _
  have hMeas : Measurable (fun p : ℝ × X => wave (p.1/w) (δ p.2)) := by
    unfold wave
    fun_prop
  have hI : Integrable f ((volume : Measure ℝ).prod μ) := by
    refine (hψ.norm.mul_prod hξ.norm).mono'
      ((hψ.aestronglyMeasurable.comp_fst.mul hξ.aestronglyMeasurable.comp_snd).mul
        hMeas.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [show ‖f p‖ = ‖ψ p.1 * ξ p.2 * wave (p.1/w) (δ p.2)‖ from rfl,
      norm_mul, hWave, mul_one, norm_mul]
  change ⟪u, ∫ t, ψ t • countConjugation A w T v t⟫_ℂ = _
  rw [← integral_inner (countAverage_integrable A w T hψ v)]
  simp_rw [inner_smul_right]
  calc
    _ = ∫ t, ∫ x, f (t,x) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      change ψ t * ⟪u, A.bounded (wave (t/w)) (T (A.bounded (wave (-t/w)) v))⟫_ℂ = _
      rw [hKernel t, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
    _ = ∫ x, (∫ t, f (t,x)) ∂μ := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hFlat] with x hx
      have he : (fun t => f (t,x)) = fun t => ξ x * (ψ t * wave (t/w) (δ x)) := by
        funext t
        simp only [f, mul_assoc, mul_left_comm]
      rw [he, integral_const_mul]
      by_cases h : ξ x = 0
      · rw [h, zero_mul]
      · rw [hx h, mul_one]

end QG.Scalar.Fields
