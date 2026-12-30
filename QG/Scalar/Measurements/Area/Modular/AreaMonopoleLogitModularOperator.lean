import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitMultiplierAdjoint

/-! The scalar modular operator is the square of the positive polar factor. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

private abbrev Freq (c : Constants) := Lp ℂ 2 (areaMonopoleLogitMeasure c)

open private volume_ac measure_ac_volume density_measurable from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private half_continuous delta_continuous half_pos from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitPolar
open private mul_ae_congr from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitMultiplierAdjoint

private theorem covariance_inner (c : Constants) (u v : Freq c) :
    ⟪u, v⟫_ℂ = ∫ p, (areaMonopoleLogitWeight c p : ℂ) * (conj (u p) * v p) := by
  have h (f : ℝ → ℂ) : (∫ p, f p ∂areaMonopoleLogitMeasure c) =
      ∫ p, (areaMonopoleLogitWeight c p : ℂ) * f p := by
    rw [areaMonopoleLogitMeasure,
      integral_withDensity_eq_integral_toReal_smul (density_measurable c) (by simp)]
    simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, Complex.real_smul]
  simpa only [L2.inner_def, RCLike.inner_apply'] using h (fun p => conj (u p) * v p)

theorem areaMonopoleLogitModularConj_inner (c : Constants) (u v : Freq c) :
    ⟪areaMonopoleLogitModularConj c u, areaMonopoleLogitModularConj c v⟫_ℂ = ⟪v, u⟫_ℂ := by
  rw [covariance_inner, covariance_inner]
  let z := fun p => (areaMonopoleLogitWeight c p : ℂ) * (conj (v p) * u p)
  have he : (fun p => (areaMonopoleLogitWeight c p : ℂ) *
      (conj (areaMonopoleLogitModularConj c u p) * areaMonopoleLogitModularConj c v p))
      =ᵐ[volume] (z ∘ Neg.neg) := by
    filter_upwards [areaMonopoleLogitModularConj_ae c u, areaMonopoleLogitModularConj_ae c v]
      with p hu hv
    rw [hu, hv]
    simp only [z, Function.comp_apply, areaMonopoleLogitModularConjFun,
      areaMonopoleLogitTomita, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
      areaMonopoleLogitWeight_reflect, Complex.ofReal_mul]
    rw [show Real.exp (-(2 * Real.pi * p)) = areaMonopoleLogitHalf p ^ 2 from
      (areaMonopoleLogitHalf_sq p).symm, Complex.ofReal_pow]
    ring
  rw [integral_congr_ae he]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding z

private theorem half_mul_half (v : ℝ → ℂ) :
    areaMonopoleLogitMul areaMonopoleLogitHalf (areaMonopoleLogitMul areaMonopoleLogitHalf v) =
      areaMonopoleLogitMul areaMonopoleLogitDelta v := by
  funext p
  rw [areaMonopoleLogitMul, areaMonopoleLogitMul, areaMonopoleLogitMul, ← mul_assoc,
    ← Complex.ofReal_mul, ← pow_two, areaMonopoleLogitHalf_sq]

private theorem half_memLp_of_delta (c : Constants) (u : Freq c)
    (hδ : MemLp (areaMonopoleLogitMul areaMonopoleLogitDelta u) 2 (areaMonopoleLogitMeasure c)) :
    MemLp (areaMonopoleLogitMul areaMonopoleLogitHalf u) 2 (areaMonopoleLogitMeasure c) := by
  have hm : AEStronglyMeasurable (areaMonopoleLogitMul areaMonopoleLogitHalf u)
      (areaMonopoleLogitMeasure c) :=
    (Complex.continuous_ofReal.comp half_continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine ((Lp.memLp u).norm.add hδ.norm).of_le hm (ae_of_all _ fun p => ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  change ‖(areaMonopoleLogitHalf p : ℂ) * u p‖ ≤ ‖u p‖ +
    ‖(areaMonopoleLogitDelta p : ℂ) * u p‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (half_pos p).le, ← areaMonopoleLogitHalf_sq,
    Real.norm_of_nonneg (sq_nonneg _), ← one_add_mul]
  gcongr
  nlinarith [sq_nonneg (areaMonopoleLogitHalf p - 1)]

/-- The maximal domain of the full power is exactly the composition domain
of the two maximal positive half-powers. -/
theorem areaMonopoleLogitDelta_graph_square (c : Constants) (u z : Freq c) :
    (u, z) ∈ areaMonopoleLogitMulGraph c areaMonopoleLogitDelta ↔
      ∃ v, (u, v) ∈ areaMonopoleLogitMulGraph c areaMonopoleLogitHalf ∧
        (v, z) ∈ areaMonopoleLogitMulGraph c areaMonopoleLogitHalf := by
  constructor
  · intro hz
    change (⇑z : ℝ → ℂ) =ᵐ[volume] areaMonopoleLogitMul areaMonopoleLogitDelta u at hz
    have hδ : MemLp (areaMonopoleLogitMul areaMonopoleLogitDelta u) 2
        (areaMonopoleLogitMeasure c) := (Lp.memLp z).ae_eq ((measure_ac_volume c).ae_eq hz)
    have hM := half_memLp_of_delta c u hδ
    let v := hM.toLp (areaMonopoleLogitMul areaMonopoleLogitHalf u)
    have hv := (volume_ac c).ae_eq hM.coeFn_toLp
    refine ⟨v, hv, ?_⟩
    have he := mul_ae_congr areaMonopoleLogitHalf hv
    rw [half_mul_half] at he
    exact hz.trans he.symm
  · rintro ⟨v, hv, hz⟩
    change (⇑z : ℝ → ℂ) =ᵐ[volume] areaMonopoleLogitMul areaMonopoleLogitHalf v at hz
    have he := mul_ae_congr areaMonopoleLogitHalf hv
    rw [half_mul_half] at he
    exact hz.trans he

/-- Exact form characterization of the modular operator (S^* S), including
the maximal operator domain. The form tests every vector in the Tomita domain. -/
theorem areaMonopoleLogitDelta_graph_iff_tomita_form (c : Constants) (u z : Freq c) :
    (u, z) ∈ areaMonopoleLogitMulGraph c areaMonopoleLogitDelta ↔
      ∃ a, (u, a) ∈ range (areaMonopoleLogitTomitaPair c) ∧
        ∀ y b : Freq c, (y, b) ∈ range (areaMonopoleLogitTomitaPair c) →
          ⟪a, b⟫_ℂ = ⟪y, z⟫_ℂ := by
  rw [areaMonopoleLogitDelta_graph_square]
  constructor
  · rintro ⟨v, huv, hvz⟩
    refine ⟨areaMonopoleLogitModularConj c v,
      (areaMonopoleLogitTomita_polar_graph c _ _).2 ⟨v, huv, rfl⟩, ?_⟩
    intro y b hyb
    obtain ⟨a, hya, rfl⟩ := (areaMonopoleLogitTomita_polar_graph c _ _).1 hyb
    rw [areaMonopoleLogitModularConj_inner]
    exact (areaMonopoleLogitMulGraph_adjoint_iff c half_continuous v z).2 hvz y a hya
  · rintro ⟨a, hua, h⟩
    obtain ⟨v, huv, rfl⟩ := (areaMonopoleLogitTomita_polar_graph c _ _).1 hua
    refine ⟨v, huv, (areaMonopoleLogitMulGraph_adjoint_iff c half_continuous v z).1 ?_⟩
    intro y b hb
    have hyb := (areaMonopoleLogitTomita_polar_graph c y (areaMonopoleLogitModularConj c b)).2
      ⟨b, hb, rfl⟩
    exact (areaMonopoleLogitModularConj_inner c v b).symm.trans (h y _ hyb)

end QG.Scalar.Laboratory
