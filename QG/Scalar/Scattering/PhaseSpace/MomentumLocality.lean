import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Local bounded operators obey their Hilbert-space norm bound pointwise. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure X} [SigmaFinite μ]

omit [NormedSpace ℂ E] [SigmaFinite μ] in
private theorem indicator_energy (u : Lp E 2 μ) {B : Set X} (hB : MeasurableSet B) :
    ‖indicatorL2 hB u‖ₑ ^ 2 = ∫⁻ p in B, ‖u p‖ₑ ^ 2 ∂μ := by
  rw [enorm_Lp_sq, ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [indicatorL2_ae hB u] with p hp
  by_cases h : p ∈ B
  · rw [hp, indicator_of_mem h, indicator_of_mem h]
  · rw [hp, indicator_of_notMem h, indicator_of_notMem h, enorm_zero, zero_pow (by norm_num)]

/-- An operator commuting with every measurable base indicator has its
global norm bound pointwise on each square-integrable section. -/
theorem ae_norm_le_of_indicator_commutes (T : Lp E 2 μ →L[ℂ] Lp E 2 μ)
    (hT : ∀ (B : Set X) (hB : MeasurableSet B) u,
      T (indicatorL2 hB u) = indicatorL2 hB (T u)) (u : Lp E 2 μ) :
    ∀ᵐ p ∂μ, ‖T u p‖ ≤ ‖T‖ * ‖u p‖ := by
  have hPoint : (fun p => ‖T u p‖ₑ ^ (2 : ℕ)) ≤ᵐ[μ]
      fun p => ENNReal.ofReal (‖T‖ ^ 2) * ‖u p‖ₑ ^ (2 : ℕ) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      ((Lp.aestronglyMeasurable (T u)).enorm.pow_const _)
    intro B hB _
    have hb := T.le_opNorm (indicatorL2 hB u)
    rw [hT B hB u] at hb
    rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable u).enorm.pow_const _).restrict, ← indicator_energy (T u) hB,
      ← indicator_energy u hB]
    simpa only [ENNReal.ofReal_mul (sq_nonneg ‖T‖), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, mul_pow] using
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  filter_upwards [hPoint] with p hp
  have hx : ENNReal.ofReal (‖T u p‖ ^ 2) ≤ ENNReal.ofReal ((‖T‖ * ‖u p‖) ^ 2) := by
    simpa only [mul_pow, ENNReal.ofReal_mul (sq_nonneg ‖T‖),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hx)

end QG.Scalar.Scattering
