import QG.Scalar.Scattering.PhaseSpace.Delta

noncomputable section
open Filter MeasureTheory Measure
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

/-- A linear change of variables preserves the delta limit up to a
strictly positive Haar normalization. -/
theorem delta_linear_limit {K E : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃L[ℝ] Four × K)
    (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ a : ℝ,
      Tendsto (fun ε => ∫ y, g y * deltaApprox ε (L y).1 ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
      ((∀ y, 0 ≤ g y) → ∀ y, (L y).1 = 0 → 0 < g y → 0 < a) := by
  let ν : Measure K := addHaar
  let τ : Measure (Four × K) := (volume : Measure Four).prod ν
  have hν : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := K)).IsAddHaarMeasure
  have hvol : (volume : Measure Four).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)
  have hτ : τ.IsAddHaarMeasure := prod.instIsAddHaarMeasure (volume : Measure Four) ν
  have hmap : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor (μ.map L) τ
  have hc : 0 < (c : ℝ) := by
    exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map L) τ
  have hμ : μ.map L = c • τ := isAddLeftInvariant_eq_smul _ _
  let f : Four × K → ℝ := g ∘ L.symm
  have hf : Continuous f := hg.comp L.symm.continuous
  have hfs : HasCompactSupport f := hs.comp_homeomorph L.symm.toHomeomorph
  refine ⟨(c : ℝ) * ∫ k, f (0, k) ∂ν, ?_, ?_⟩
  · have hchange (ε : ℝ) :
        (∫ y, g y * deltaApprox ε (L y).1 ∂μ) =
          (c : ℝ) * ∫ z, f z * deltaApprox ε z.1 ∂τ := calc
      _ = ∫ z, f z * deltaApprox ε z.1 ∂μ.map L := by
        simpa only [ContinuousLinearEquiv.coe_toHomeomorph, f, Function.comp_apply,
          L.symm_apply_apply] using
          (L.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
            (fun z => f z * deltaApprox ε z.1)).symm
      _ = _ := by rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    simp_rw [hchange]
    exact (delta_product_limit ν f hf hfs).const_mul (c : ℝ)
  · intro hnonneg y hy0 hy
    refine mul_pos hc (delta_product_limit_pos ν f hf hfs (fun z => hnonneg (L.symm z)) (L y).2 ?_)
    have he : (0, (L y).2) = L y := Prod.ext hy0.symm rfl
    simpa [f, he] using hy

end QG.Scalar.Scattering
