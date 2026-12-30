import QG.Scalar.Scattering.PhaseSpace.MomentumLocality

/-! Operator norm control for a supplied pointwise representation. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredSplitting

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private indicator_energy from QG.Scalar.Scattering.PhaseSpace.MomentumLocality

set_option autoImplicit false

/-- Any pointwise representation of a bounded operator under two L² isometries
has fibre operator norm bounded almost everywhere by the global operator norm. -/
theorem groupSlice_norm {X E F H G : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (J : H ≃ₗᵢ[ℂ] Lp E 2 μ) (K : G ≃ₗᵢ[ℂ] Lp F 2 μ)
    (T : H →L[ℂ] G) (A : X → E →L[ℂ] F)
    (hT : ∀ u, ∀ᵐ z ∂μ, K (T u) z = A z (J u z)) :
    ∀ᵐ z ∂μ, ‖A z‖ ≤ ‖T‖ := by
  let S := K.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp J.symm.toLinearIsometry.toContinuousLinearMap)
  have hS (u : Lp E 2 μ) : ∀ᵐ z ∂μ, S u z = A z (u z) := by
    have h := hT (J.symm u)
    rw [J.apply_symm_apply] at h
    exact h
  have hLocal (B : Set X) (hB : MeasurableSet B) (u : Lp E 2 μ) :
      S (indicatorL2 hB u) = indicatorL2 hB (S u) := by
    apply Lp.ext
    filter_upwards [hS (indicatorL2 hB u), hS u, indicatorL2_ae hB u,
      indicatorL2_ae hB (S u)] with z hIn hOut hCutIn hCutOut
    rw [hIn, hCutIn, hCutOut]
    by_cases hz : z ∈ B
    · simpa only [Set.indicator_of_mem hz] using hOut.symm
    · simp only [Set.indicator_of_notMem hz, map_zero]
  have hNorm (u : Lp E 2 μ) : ‖S u‖ ≤ ‖T‖ * ‖u‖ := by
    change ‖K (T (J.symm u))‖ ≤ ‖T‖ * ‖u‖
    simpa only [K.norm_map, J.symm.norm_map] using T.le_opNorm (J.symm u)
  have hPointwise (u : Lp E 2 μ) : ∀ᵐ z ∂μ, ‖S u z‖ ≤ ‖T‖ * ‖u z‖ := by
    have hEnergy : (fun z => ‖S u z‖ₑ ^ (2 : ℕ)) ≤ᵐ[μ]
        fun z => ENNReal.ofReal (‖T‖ ^ 2) * ‖u z‖ₑ ^ (2 : ℕ) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
        ((Lp.aestronglyMeasurable (S u)).enorm.pow_const _)
      intro B hB _
      have hb := hNorm (indicatorL2 hB u)
      rw [hLocal B hB u] at hb
      rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable u).enorm.pow_const _).restrict,
        ← indicator_energy (S u) hB, ← indicator_energy u hB]
      simpa only [ENNReal.ofReal_mul (sq_nonneg ‖T‖), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, mul_pow] using
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    filter_upwards [hEnergy] with z hz
    have hs : ENNReal.ofReal (‖S u z‖ ^ 2) ≤ ENNReal.ofReal ((‖T‖ * ‖u z‖) ^ 2) := by
      simpa only [mul_pow, ENNReal.ofReal_mul (sq_nonneg ‖T‖),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hz
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hs)
  have hTest (n m : ℕ) : ∀ᵐ z ∂μ, z ∈ spanningSets μ n →
      ‖A z (denseSeq E m)‖ ≤ ‖T‖ * ‖denseSeq E m‖ := by
    let hs := measurableSet_spanningSets μ n
    let hm := (measure_spanningSets_lt_top μ n).ne
    let f := indicatorConstLp 2 hs hm (denseSeq E m)
    filter_upwards [hS f, hPointwise f,
      indicatorConstLp_coeFn_mem (p := 2) (hs := hs) (hμs := hm) (c := denseSeq E m)]
      with z ha hb hf hz
    rwa [ha, hf hz] at hb
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hTest n)] with z hz
  apply (A z).opNorm_le_bound (norm_nonneg T)
  intro v
  refine (denseRange_denseSeq E).induction_on v
    (isClosed_le (by fun_prop : Continuous fun w => ‖A z w‖)
      (by fun_prop : Continuous fun w : E => ‖T‖ * ‖w‖)) ?_
  intro m
  exact hz (spanningSetsIndex μ z) m (mem_spanningSetsIndex μ z)

end QG.Scalar.Integration.RegisteredSplitting
