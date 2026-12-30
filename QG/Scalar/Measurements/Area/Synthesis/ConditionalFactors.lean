import QG.Scalar.Measurements.Area.Synthesis.Conditional
import QG.Scalar.Measurements.Area.Synthesis.MultiplierLimits

/-! Supplying the conditional symbol from centered Wick approximations
and a measurable cell of exterior coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Area.Synthesis

/-- A measurable exterior support and exterior cylinder approximations
to the corrected Wick quadratic supply the factorization needed for the
bounded conditional multiplier. The family includes the two fixed linear
variables at the specified indices. -/
theorem conditionalLeftMultiplier_factors {ι : Type} {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) (b : WhiteBasis) (u : ι → realFrameSpace)
    (iU iCorrected : ι) (uV : realFrameSpace) (Qtilde : WickForm)
    (D : Set (ι → ℝ)) (hD : MeasurableSet D)
    (g : ℕ → Lp ℝ 2 Gaussian.law) (hg : Tendsto g atTop (𝓝 (Qtilde.quadraticPart.random b)))
    (φ : ℕ → (ι → ℝ) → ℝ) (hφ : ∀ n, Measurable (φ n))
    (hRep : ∀ n, ∀ᵐ y ∂Gaussian.law, g n y = φ n (whiteVariables b u y)) :
    ∃ ψ : (ι → ℝ) → ℂ, Measurable ψ ∧
      ∀ᵐ y ∂Gaussian.law, ψ (whiteVariables b u y) =
        conditionalLeftMultiplier A hL b (u iU) uV (u iCorrected) Qtilde
          (whiteVariables b u ⁻¹' D) y := by
  obtain ⟨q, hq, hqRep⟩ :=
    whiteVariables_factor_limit b u g (Qtilde.quadraticPart.random b) hg φ hφ hRep
  let ψ (z : ι → ℝ) : ℂ :=
    Complex.exp (((-z iU / 2 + ‖uV‖^2 / 4 : ℝ) : ℂ) +
      Complex.I * (((-q z - z iCorrected / (2 * c.hbar) +
        scaledShear A hL uV uV uV / (6 * c.hbar)) / L : ℝ) : ℂ))
  have hψ : Measurable ψ := by
    have hU : Measurable (fun z : ι → ℝ => z iU) := measurable_pi_apply _
    have hCorrected : Measurable (fun z : ι → ℝ => z iCorrected) := measurable_pi_apply _
    unfold ψ
    fun_prop
  refine ⟨D.indicator ψ, hψ.indicator hD, ?_⟩
  filter_upwards [hqRep] with y hy
  by_cases h : whiteVariables b u y ∈ D
  · have he : y ∈ whiteVariables b u ⁻¹' D := h
    rw [conditionalLeftMultiplier, indicator_of_mem h, indicator_of_mem he]
    simp only [ψ, whiteVariables, ← hy]
  · have he : y ∉ whiteVariables b u ⁻¹' D := h
    rw [conditionalLeftMultiplier, indicator_of_notMem h, indicator_of_notMem he]

end QG.Scalar.Measurements.Area.Synthesis
