import QG.Scalar.Measurements.Area.Synthesis.GaussianMultiplierCommute

/-! Measurable symbols for limits of exterior cylinder tests. -/

noncomputable section

open Filter MeasureTheory QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Area.Synthesis

/-- An `L²` limit of real Gaussian functions that factor through the
chosen coordinates again has a measurable symbol in those coordinates.
This applies to the centered Wick quadratic after its finite tensor
approximations have been expressed in the same variables. -/
theorem whiteVariables_factor_limit {ι : Type} (b : WhiteBasis) (u : ι → realFrameSpace)
    (g : ℕ → Lp ℝ 2 Gaussian.law) (v : Lp ℝ 2 Gaussian.law)
    (hg : Tendsto g atTop (𝓝 v)) (φ : ℕ → (ι → ℝ) → ℝ)
    (hφ : ∀ n, Measurable (φ n))
    (hRep : ∀ n, ∀ᵐ y ∂Gaussian.law, g n y = φ n (whiteVariables b u y)) :
    ∃ ψ : (ι → ℝ) → ℝ, Measurable ψ ∧
      ∀ᵐ y ∂Gaussian.law, v y = ψ (whiteVariables b u y) := by
  obtain ⟨m, _, hm⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨fun z => Filter.limsup (fun n => φ (m n) z) atTop,
    Measurable.limsup (fun n => hφ (m n)), ?_⟩
  filter_upwards [hm, ae_all_iff.mpr hRep] with y hy hz
  exact ((hy.congr fun n => hz (m n)).limsup_eq).symm

end QG.Scalar.Measurements.Area.Synthesis
