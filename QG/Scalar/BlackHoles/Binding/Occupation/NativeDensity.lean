import QG.Canonical.BlackHoles.Capture
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Half-density transport of physical spatial rows to a common fine-label measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped ENNReal

namespace QG.Scalar.Binding.NativeDensity

abbrev Index := Front.Fine × Space3

private abbrev spatial (ν : Measure Front.Fine) : Measure Index := ν.prod (volume : Measure Space3)

variable {ρ μ : Measure Front.Fine} [SigmaFinite ρ] [IsFiniteMeasure μ]

private def density (ρ μ : Measure Front.Fine) (q : Index) : ℝ≥0∞ := ρ.rnDeriv μ q.1

private def half (ρ μ : Measure Front.Fine) (q : Index) : ℝ := Real.sqrt (density ρ μ q).toReal

omit [SigmaFinite ρ] [IsFiniteMeasure μ] in
private theorem density_measurable : Measurable (density ρ μ) :=
  (Measure.measurable_rnDeriv ρ μ).comp measurable_fst

omit [IsFiniteMeasure μ] in
private theorem density_finite : ∀ᵐ q ∂spatial μ, density ρ μ q < ∞ :=
  (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Space3))).ae
    (Measure.rnDeriv_lt_top ρ μ)

omit [SigmaFinite ρ] [IsFiniteMeasure μ] in
private theorem half_measurable : Measurable (half ρ μ) :=
  Real.continuous_sqrt.measurable.comp density_measurable.ennreal_toReal

private theorem spatial_withDensity (h : ρ ≪ μ) :
    (spatial μ).withDensity (density ρ μ) = spatial ρ := by
  unfold spatial density
  rw [← prod_withDensity_left (Measure.measurable_rnDeriv ρ μ), Measure.withDensity_rnDeriv_eq ρ μ h]

/-- An original almost-everywhere statement holds on the reference wherever the density is nonzero. -/
theorem ae_of_density_ne_zero (h : ρ ≪ μ) {P : Index → Prop} (hP : ∀ᵐ q ∂spatial ρ, P q) :
    ∀ᵐ q ∂spatial μ, (ρ.rnDeriv μ q.1).toReal ≠ 0 → P q := by
  rw [← spatial_withDensity h, ae_withDensity_iff density_measurable] at hP
  exact hP.mono fun q hq hn => hq fun hz => hn (by
    change (density ρ μ q).toReal = 0
    rw [hz, ENNReal.toReal_zero])

variable (H : Hilbert)

private theorem half_smul_congr (h : ρ ≪ μ) {v w : Index → H.E} (he : v =ᵐ[spatial ρ] w) :
    (fun q => half ρ μ q • v q) =ᵐ[spatial μ] fun q => half ρ μ q • w q := by
  filter_upwards [ae_of_density_ne_zero h he] with q hq
  by_cases hz : (ρ.rnDeriv μ q.1).toReal = 0
  · simp [half, density, hz]
  · rw [hq hz]

private theorem half_smul_aestronglyMeasurable (h : ρ ≪ μ) {v : Index → H.E}
    (hv : AEStronglyMeasurable v (spatial ρ)) :
    AEStronglyMeasurable (fun q => half ρ μ q • v q) (spatial μ) :=
  (half_measurable.stronglyMeasurable.smul hv.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (half_smul_congr H h hv.ae_eq_mk).symm

omit [SigmaFinite ρ] [IsFiniteMeasure μ] in
private theorem half_smul_enorm_sq (q : Index) (u : H.E) (hd : density ρ μ q < ∞) :
    ‖half ρ μ q • u‖ₑ ^ (2 : ℕ) = density ρ μ q * ‖u‖ₑ ^ (2 : ℕ) := by
  have hnonneg : 0 ≤ half ρ μ q := Real.sqrt_nonneg _
  have hn : ‖half ρ μ q‖ₑ = ENNReal.ofReal (half ρ μ q) := by
    rw [← ofReal_norm, Real.norm_of_nonneg hnonneg]
  rw [enorm_smul, mul_pow, hn, ← ENNReal.ofReal_pow hnonneg, half,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd.ne]

private theorem half_smul_lintegral (h : ρ ≪ μ) {v : Index → H.E}
    (hv : AEStronglyMeasurable v (spatial ρ)) :
    (∫⁻ q, ‖half ρ μ q • v q‖ₑ ^ (2 : ℕ) ∂spatial μ) = ∫⁻ q, ‖v q‖ₑ ^ (2 : ℕ) ∂spatial ρ := by
  rw [← spatial_withDensity h] at hv ⊢
  rw [lintegral_withDensity_eq_lintegral_mul₀' density_measurable.aemeasurable
    (hv.enorm.pow_const (2 : ℕ))]
  exact lintegral_congr_ae (density_finite.mono fun q hq => half_smul_enorm_sq H q (v q) hq)

private theorem eLpNorm_two_sq {v : Index → H.E} {ν : Measure Index}
    (hv : AEStronglyMeasurable v ν) : eLpNorm v 2 ν ^ (2 : ℕ) = ∫⁻ q, ‖v q‖ₑ ^ (2 : ℕ) ∂ν := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hv, ENNReal.toReal_ofNat]
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := v) (μ := ν) (by norm_num : (0 : ℝ) < 2)).symm

private theorem half_smul_memLp (h : ρ ≪ μ) (v : Lp H.E 2 (spatial ρ)) :
    MemLp (fun q => half ρ μ q • v q) 2 (spatial μ) := by
  have hv := Lp.aestronglyMeasurable v
  have hm := half_smul_aestronglyMeasurable H h hv
  have he : eLpNorm (fun q => half ρ μ q • v q) 2 (spatial μ) ^ (2 : ℕ) =
      eLpNorm v 2 (spatial ρ) ^ (2 : ℕ) := by
    rw [eLpNorm_two_sq H hm, eLpNorm_two_sq H hv, half_smul_lintegral H h hv]
  rw [memLp_iff]
  have ht : eLpNorm v 2 (spatial ρ) < ∞ := Lp.memLp v
  by_contra! hf
  rw [top_unique hf, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact (ENNReal.pow_lt_top ht).ne he.symm

private def weightedLp (h : ρ ≪ μ) (v : Lp H.E 2 (spatial ρ)) : Lp H.E 2 (spatial μ) :=
  (half_smul_memLp H h v).toLp _

private theorem weightedLp_ae (h : ρ ≪ μ) (v : Lp H.E 2 (spatial ρ)) :
    ⇑(weightedLp H h v) =ᵐ[spatial μ] fun q => half ρ μ q • v q :=
  (half_smul_memLp H h v).coeFn_toLp

/-- Multiplication by the positive half-density is a complex linear isometry. -/
def J (h : ρ ≪ μ) : Lp H.E 2 (spatial ρ) →ₗᵢ[ℂ] Lp H.E 2 (spatial μ) where
  toFun := weightedLp H h
  map_add' v w := by
    apply Lp.ext
    filter_upwards [weightedLp_ae H h (v + w), weightedLp_ae H h v, weightedLp_ae H h w,
      Lp.coeFn_add (weightedLp H h v) (weightedLp H h w),
      half_smul_congr H h (Lp.coeFn_add v w)] with q hsum hv hw hadd horig
    rw [hsum, hadd, Pi.add_apply, hv, hw, horig, Pi.add_apply, smul_add]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [weightedLp_ae H h (a • v), weightedLp_ae H h v,
      Lp.coeFn_smul a (weightedLp H h v), half_smul_congr H h (Lp.coeFn_smul a v)]
      with q hav hv hsmul horig
    change weightedLp H h (a • v) q = (a • weightedLp H h v) q
    rw [hav, hsmul, Pi.smul_apply, hv, horig, Pi.smul_apply, smul_comm (half ρ μ q) a]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(half_smul_memLp H h v).toLp _‖ ^ 2 = ‖v‖ ^ 2
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.toReal_pow]
    congr 1
    rw [eLpNorm_two_sq H (half_smul_memLp H h v).aestronglyMeasurable,
      eLpNorm_two_sq H (Lp.aestronglyMeasurable v)]
    exact half_smul_lintegral H h (Lp.aestronglyMeasurable v)

theorem J_ae (h : ρ ≪ μ) (v : Lp H.E 2 (spatial ρ)) :
    ∀ᵐ q ∂spatial μ, J H h v q = Real.sqrt ((ρ.rnDeriv μ q.1).toReal) • v q :=
  weightedLp_ae H h v

/-- Squared norms agree on every measurable event under the transported law. -/
theorem J_sqIntegral (h : ρ ≪ μ) (v : Lp H.E 2 (spatial ρ)) {S : Set Index} (hS : MeasurableSet S) :
    (∫ q in S, ‖J H h v q‖ ^ 2 ∂spatial μ) = ∫ q in S, ‖v q‖ ^ 2 ∂spatial ρ := by
  calc
    _ = ∫ q in S, (density ρ μ q).toReal • ‖v q‖ ^ 2 ∂spatial μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (J_ae H h v)] with q hq
      rw [hq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ENNReal.toReal_nonneg]
      rfl
    _ = ∫ q in S, ‖v q‖ ^ 2 ∂(spatial μ).withDensity (density ρ μ) :=
      (setIntegral_withDensity_eq_setIntegral_toReal_smul density_measurable
        (ae_restrict_of_ae density_finite) (fun q => ‖v q‖ ^ 2) hS).symm
    _ = _ := congrArg (fun ν => ∫ q in S, ‖v q‖ ^ 2 ∂ν) (spatial_withDensity h)

end QG.Scalar.Binding.NativeDensity
