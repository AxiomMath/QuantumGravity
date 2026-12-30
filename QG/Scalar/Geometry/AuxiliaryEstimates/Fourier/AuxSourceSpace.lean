import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxGraphInterchange
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeMonomial

/-! Weighted source modes as complete spaces with Lebesgue densities. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem weight_ne_zero (s : ℕ) (l : ℤ) (k : Space3) : (auxModeWeight s l k : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold auxModeWeight bracket
  positivity

private theorem harmonicLp_enorm_eq (f : HarmonicLp p) : ‖f‖ₑ = ∑' l, ‖f l‖ₑ := by
  have hs : Summable (fun l => ‖f l‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (lp.memℓp f).summable
      (show 0 < (1 : ℝ≥0∞).toReal by norm_num)
  have hn : ‖f‖ = ∑' l, ‖f l‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, one_div_one] using lp.norm_eq_tsum_rpow
      (show 0 < (1 : ℝ≥0∞).toReal by norm_num) f
  simpa only [ofReal_norm, ← hn] using
    (ENNReal.ofReal_tsum_of_nonneg (fun l => norm_nonneg (f l)) hs)

/-- Remove the price weight from the Lebesgue density of each harmonic. -/
def sourceDensity (s : ℕ) (f : HarmonicLp p) : ModeDensity :=
  fun l k => ((auxModeWeight s l k : ℂ)⁻¹) * f l k

theorem sourceDensity_measurable (s : ℕ) (f : HarmonicLp p) (l : ℤ) :
    Measurable (sourceDensity s f l) :=
  (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.inv.mul
    (Lp.stronglyMeasurable (f l)).measurable

theorem weightedMode_sourceDensity (s : ℕ) (f : HarmonicLp p) (l : ℤ) :
    weightedMode s (sourceDensity s f) l = f l := by
  funext k
  rw [weightedMode, sourceDensity, ← mul_assoc, mul_inv_cancel₀ (weight_ne_zero s l k), one_mul]

theorem modeSourceNorm_sourceDensity (s : ℕ) (f : HarmonicLp p) :
    modeSourceNorm s p (sourceDensity s f) = ‖f‖ₑ := by
  simp only [modeSourceNorm, weightedMode_sourceDensity, ← Lp.enorm_def, harmonicLp_enorm_eq]

omit [Fact (1 ≤ p)] in
private theorem memLp_weightedMode {s : ℕ} {f : ModeDensity}
    (hc : modeSourceNorm s p f < ∞) (l : ℤ) : MemLp (weightedMode s f l) p volume :=
  (ENNReal.le_tsum l).trans_lt hc

/-- Bundle finite weighted densities as an element of the complete source space. -/
def sourceOfMode {s : ℕ} {f : ModeDensity}
    (hc : modeSourceNorm s p f < ∞) : HarmonicLp p :=
  ⟨fun l => (memLp_weightedMode hc l).toLp (weightedMode s f l), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Lp.norm_toLp] using ENNReal.summable_toReal hc.ne⟩

theorem sourceDensity_sourceOfMode {s : ℕ} {f : ModeDensity}
    (hc : modeSourceNorm s p f < ∞) (l : ℤ) : sourceDensity s (sourceOfMode hc) l =ᵐ[volume] f l := by
  filter_upwards [(memLp_weightedMode hc l).coeFn_toLp] with k hk
  change ((auxModeWeight s l k : ℂ)⁻¹) * (memLp_weightedMode hc l).toLp (weightedMode s f l) k = f l k
  rw [hk, weightedMode, ← mul_assoc, inv_mul_cancel₀ (weight_ne_zero s l k), one_mul]

theorem source_eq_of_density_ae {s : ℕ} {f g : HarmonicLp p}
    (h : ∀ l, sourceDensity s f l =ᵐ[volume] sourceDensity s g l) : f = g := by
  apply Subtype.ext
  funext l
  apply Lp.ext
  have hf := weightedMode_sourceDensity s f l
  have hg := weightedMode_sourceDensity s g l
  filter_upwards [h l] with k hk
  rw [← congrFun hf k, ← congrFun hg k]
  simp only [weightedMode, hk]

theorem enorm_sourceOfMode {s : ℕ} {f : ModeDensity}
    (hc : modeSourceNorm s p f < ∞) : ‖sourceOfMode hc‖ₑ = modeSourceNorm s p f :=
  (modeSourceNorm_sourceDensity s (sourceOfMode hc)).symm.trans
    (modeSourceNorm_congr_ae (sourceDensity_sourceOfMode hc))

theorem sourceDensity_add (s : ℕ) (f g : HarmonicLp p) (l : ℤ) :
    sourceDensity s (f + g) l =ᵐ[volume] (sourceDensity s f + sourceDensity s g) l := by
  filter_upwards [Lp.coeFn_add (f l) (g l)] with k hk
  simp only [sourceDensity, lp.coeFn_add, Pi.add_apply, hk, mul_add]

theorem sourceDensity_sub (s : ℕ) (f g : HarmonicLp p) (l : ℤ) :
    sourceDensity s (f - g) l =ᵐ[volume] (sourceDensity s f - sourceDensity s g) l := by
  filter_upwards [Lp.coeFn_sub (f l) (g l)] with k hk
  simp only [sourceDensity, lp.coeFn_sub, Pi.sub_apply, hk, mul_sub]

theorem sourceDensity_smul (s : ℕ) (a : ℂ) (f : HarmonicLp p) (l : ℤ) :
    sourceDensity s (a • f) l =ᵐ[volume] (a • sourceDensity s f) l := by
  filter_upwards [Lp.coeFn_smul a (f l)] with k hk
  simp only [sourceDensity, lp.coeFn_smul, Pi.smul_apply, hk, smul_eq_mul, mul_left_comm]

end QG.Scalar.Geometry.AuxiliaryPrice
