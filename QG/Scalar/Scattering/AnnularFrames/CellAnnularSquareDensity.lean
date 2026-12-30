import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Absorb a positive density in L² by multiplying each coefficient by its square root. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame

open private eLpNorm_two_pow memLp_two_iff from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (μ : Measure X) (r : X → ℝ) (hr : Measurable r) (hpos : ∀ x, 0 < r x)

private abbrev squareDensity (r : X → ℝ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (r x ^ 2)

include hr in
private theorem measurable_squareDensity : Measurable (squareDensity r) :=
  ENNReal.measurable_ofReal.comp (hr.pow_const 2)

include hr hpos

private theorem ac_squareDensity : μ ≪ μ.withDensity (squareDensity r) :=
  withDensity_absolutelyContinuous' (measurable_squareDensity r hr).aemeasurable
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos (hpos x)))

private theorem squareDensity_integral {f : X → E}
    (hf : AEStronglyMeasurable f (μ.withDensity (squareDensity r))) :
    ∫⁻ x, ‖(r x : ℂ) • f x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ.withDensity (squareDensity r) := by
  rw [lintegral_withDensity_eq_lintegral_mul₀' (measurable_squareDensity r hr).aemeasurable
    (hf.enorm.pow_const 2)]
  apply lintegral_congr
  intro x
  have hn : ‖(r x : ℂ)‖ₑ = ENNReal.ofReal (r x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hpos x).le]
  rw [enorm_smul, mul_pow, hn, ← ENNReal.ofReal_pow (hpos x).le]
  rfl

private theorem squareDensity_smul_memLp (f : Lp E 2 (μ.withDensity (squareDensity r))) :
    MemLp (fun x => (r x : ℂ) • f x) 2 μ := by
  have hs : AEStronglyMeasurable (fun x => (r x : ℂ) • f x) μ :=
    (Complex.continuous_ofReal.measurable.comp hr).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable f).mono_ac (ac_squareDensity μ r hr hpos))
  rw [memLp_two_iff hs, squareDensity_integral μ r hr hpos (Lp.aestronglyMeasurable f)]
  exact (memLp_two_iff (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private def squareDensityIsometry :
    Lp E 2 (μ.withDensity (squareDensity r)) →ₗᵢ[ℂ] Lp E 2 μ where
  toFun f := (squareDensity_smul_memLp μ r hr hpos f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(squareDensity_smul_memLp μ r hr hpos (f + g)).coeFn_toLp,
      (squareDensity_smul_memLp μ r hr hpos f).coeFn_toLp,
      (squareDensity_smul_memLp μ r hr hpos g).coeFn_toLp,
      (ac_squareDensity μ r hr hpos).ae_le (Lp.coeFn_add f g),
      Lp.coeFn_add ((squareDensity_smul_memLp μ r hr hpos f).toLp _)
        ((squareDensity_smul_memLp μ r hr hpos g).toLp _)]
      with x hfg hf hg h₁ h₂
    rw [hfg, h₂, Pi.add_apply, hf, hg, h₁, Pi.add_apply, smul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(squareDensity_smul_memLp μ r hr hpos (a • f)).coeFn_toLp,
      (squareDensity_smul_memLp μ r hr hpos f).coeFn_toLp,
      (ac_squareDensity μ r hr hpos).ae_le (Lp.coeFn_smul a f),
      Lp.coeFn_smul a ((squareDensity_smul_memLp μ r hr hpos f).toLp _)]
      with x haf hf h₁ h₂
    change ((squareDensity_smul_memLp μ r hr hpos (a • f)).toLp _) x =
      (a • (squareDensity_smul_memLp μ r hr hpos f).toLp _) x
    rw [haf, h₂, Pi.smul_apply, hf, h₁, Pi.smul_apply, smul_comm (r x : ℂ) a]
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(squareDensity_smul_memLp μ r hr hpos f).toLp _‖ ^ 2 = ‖f‖ ^ 2
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.toReal_pow]
    congr 1
    rw [eLpNorm_two_pow (squareDensity_smul_memLp μ r hr hpos f).aestronglyMeasurable,
      eLpNorm_two_pow (Lp.aestronglyMeasurable f)]
    exact squareDensity_integral μ r hr hpos (Lp.aestronglyMeasurable f)

private theorem ae_squareDensityIsometry (f : Lp E 2 (μ.withDensity (squareDensity r))) :
    ⇑(squareDensityIsometry μ r hr hpos f) =ᵐ[μ] fun x => (r x : ℂ) • f x :=
  (squareDensity_smul_memLp μ r hr hpos f).coeFn_toLp

/-- Multiplication by the real and strictly positive square root of the
density identifies the two L² Hilbert norms, with an onto inverse. -/
def l2SquareDensityEquiv : Lp E 2 (μ.withDensity (squareDensity r)) ≃ₗᵢ[ℂ] Lp E 2 μ := by
  apply LinearIsometryEquiv.ofSurjective (squareDensityIsometry μ r hr hpos)
  intro f
  let g (x : X) := ((r x : ℂ)⁻¹) • f x
  have hsg : AEStronglyMeasurable g (μ.withDensity (squareDensity r)) :=
    ((Complex.continuous_ofReal.measurable.comp hr).inv.aestronglyMeasurable).smul
      ((Lp.aestronglyMeasurable f).mono_ac (withDensity_absolutelyContinuous μ (squareDensity r)))
  have hfg (x : X) : (r x : ℂ) • g x = f x := by
    have hn : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
    simp [g, smul_smul, mul_inv_cancel₀ hn]
  have hg : MemLp g 2 (μ.withDensity (squareDensity r)) := by
    apply (memLp_two_iff hsg).mpr
    rw [← squareDensity_integral μ r hr hpos hsg]
    simp_rw [hfg]
    exact (memLp_two_iff (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine ⟨hg.toLp g, ?_⟩
  apply Lp.ext
  filter_upwards [ae_squareDensityIsometry μ r hr hpos (hg.toLp g),
    (ac_squareDensity μ r hr hpos).ae_le hg.coeFn_toLp] with x h₁ h₂
  exact h₁.trans ((congrArg ((r x : ℂ) • ·) h₂).trans (hfg x))

theorem ae_l2SquareDensityEquiv (f : Lp E 2 (μ.withDensity (squareDensity r))) :
    ⇑(l2SquareDensityEquiv μ r hr hpos f) =ᵐ[μ] fun x => (r x : ℂ) • f x :=
  ae_squareDensityIsometry μ r hr hpos f

end QG.Scalar.Scattering.AnnularFrame
