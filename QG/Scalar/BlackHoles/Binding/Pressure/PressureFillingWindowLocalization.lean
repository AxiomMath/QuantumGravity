import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowFourier

/-! Passing the short-flight exterior estimates through the literal final shell cutoff. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral Set

namespace QG.Scalar.Binding.PressureFillingWindowLocalization

open PressureFillingFinalWindow (windowOp)
open PressureFillingNeutralSpectral (translation)
open PressureFillingWindowFourier
open private windowWeight windowWeight_norm from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowFourier

variable {c : Constants} (x : Realized c)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A bounded exterior read on the literal final shell is controlled by its
short-flight read on the same original vector and the integrated Fourier tail.
The estimate is independent of the carrier dimension and the energy centre. -/
theorem windowOp_read_bound {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ∀ {R A σ : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (T : x.H.E →L[ℂ] E) (e : ℝ) (v : x.H.E) (ε : ℝ), 0 ≤ ε →
        (∀ (t : ℝ) (y : Space3), |t| < ρ → ‖y‖ < ρ →
          ‖T (translation x (A • y) (x.F.free (-(A * c.length * t)) v))‖ ≤ ε) →
        ‖T (windowOp x e σ v)‖ ≤
          (∫ z, ‖windowKernel z‖) * ε + ‖T‖ * (C / R ^ p) * ‖v‖ := by
  obtain ⟨C, hC, hTail⟩ := window_fourier_collar x hδ hρ p
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ R A σ hR hA hσ hK T e v ε hε hLocal
  let S := (outsideCollar A σ ρ)ᶜ
  let g := windowIntegrand x e A σ v
  let w : FourierFour → ℝ := fun z => ‖windowKernel z‖
  have hg : Integrable g := windowIntegrand_integrable x e A σ v
  have hS : MeasurableSet S := (outsideCollar_measurable A σ ρ).compl
  have hw : Integrable w := windowKernel.integrable.norm
  have hConst : ∀ z ∈ S, ‖T (g z)‖ ≤ w z * ε := by
    intro z hz
    obtain ⟨ht, hy⟩ := insideCollar_components hz
    dsimp only [g, w, windowIntegrand, PressureFillingOrbitIntegral.orbitIntegrand]
    rw [map_smul, norm_smul, windowWeight_norm, windowOrbit_split]
    exact mul_le_mul_of_nonneg_left (hLocal _ _ ht hy) (norm_nonneg _)
  have hCore : ‖T (∫ z in S, g z)‖ ≤ (∫ z, w z) * ε := by
    rw [← T.integral_comp_comm hg.integrableOn]
    calc
      _ ≤ ∫ z in S, ‖T (g z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in S, w z * ε :=
        setIntegral_mono_on (T.integrable_comp hg).norm.integrableOn
          (hw.mul_const _).integrableOn hS hConst
      _ ≤ ∫ z, w z * ε :=
        setIntegral_le_integral (hw.mul_const _) (ae_of_all _ fun _ => by dsimp [w]; positivity)
      _ = _ := integral_mul_const _ _
  calc
    _ ≤ ‖T (∫ z in S, g z)‖ + ‖T (windowOp x e σ v - ∫ z in S, g z)‖ := by
      rw [map_sub]
      exact norm_le_insert' _ _
    _ ≤ (∫ z, w z) * ε + ‖T‖ * ((C / R ^ p) * ‖v‖) :=
      add_le_add hCore ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hTail hR hA hσ hK e v) (norm_nonneg _)))
    _ = _ := by dsimp [w]; ring

/-- In particular, an exterior operator bound on a coherent carrier passes
through the window with the same vector norm and an additive collar tail. -/
theorem windowOp_read {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {R A σ : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (T : x.H.E →L[ℂ] E) (e : ℝ) (v : x.H.E) (ε : ℝ), 0 ≤ ε →
        (∀ (t : ℝ) (y : Space3), |t| < ρ → ‖y‖ < ρ →
          ‖T (translation x (A • y) (x.F.free (-(A * c.length * t)) v))‖ ≤ ε * ‖v‖) →
        ‖T (windowOp x e σ v)‖ ≤
          ((∫ z, ‖windowKernel z‖) * ε + ‖T‖ * (C / R ^ p)) * ‖v‖ := by
  obtain ⟨C, hC, hRead⟩ := windowOp_read_bound x hδ hρ p
  refine ⟨C, hC, fun hR hA hσ hWidth T e v ε hε hLocal => ?_⟩
  simpa only [add_mul, mul_assoc] using
    hRead hR hA hσ hWidth T e v (ε * ‖v‖) (mul_nonneg hε (norm_nonneg _)) hLocal

end QG.Scalar.Binding.PressureFillingWindowLocalization
