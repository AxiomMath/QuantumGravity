import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAuxNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open scoped ENNReal

theorem flight_frame_load_dual {f g a b e : Function3} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : MemLp f (6/5) volume) (hfl : lpNorm f (6/5) volume ≤ L)
    (hg : MemLp g 2 volume) (hgl : lpNorm g 2 volume ≤ L)
    (ha : MemLp a 6 volume) (ham : lpNorm a 6 volume ≤ M)
    (hb : MemLp b 2 volume) (hbm : lpNorm b 2 volume ≤ M)
    (he : ∀ᵐ x ∂volume, ‖e x‖ ≤ ‖f x‖ * a x + ‖g x‖ * b x) :
    |∫ x, e x| ≤ 2 * L * M := by
  by_cases heInt : Integrable e
  · let : ENNReal.HolderConjugate (6 / 5) 6 := by
      rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (.inl (by norm_num)) (.inl (by norm_num))]
      calc
        (5 : ℝ≥0∞) / 6 + 6⁻¹ = (5 + 1) * 6⁻¹ := by rw [add_mul, one_mul, div_eq_mul_inv]
        _ = 1 := by norm_num [ENNReal.mul_inv_cancel]
    obtain ⟨hFA, hFABound⟩ := spatial_holder_pair hf.norm ha
    obtain ⟨hGB, hGBBound⟩ := spatial_holder_pair hg.norm hb
    rw [lpNorm_norm hf.aestronglyMeasurable] at hFABound
    rw [lpNorm_norm hg.aestronglyMeasurable] at hGBBound
    calc
      |∫ x, e x| ≤ ∫ x, ‖e x‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm e
      _ ≤ ∫ x, ‖f x‖ * a x + ‖g x‖ * b x :=
        integral_mono_ae heInt.norm (hFA.add hGB) he
      _ = (∫ x, ‖f x‖ * a x) + ∫ x, ‖g x‖ * b x := integral_add hFA hGB
      _ ≤ L * M + L * M := add_le_add
        ((le_abs_self _).trans (hFABound.trans (mul_le_mul hfl ham lpNorm_nonneg hL)))
        ((le_abs_self _).trans (hGBBound.trans (mul_le_mul hgl hbm lpNorm_nonneg hL)))
      _ = 2 * L * M := by rw [two_mul, add_mul]
  · rw [integral_undef heInt, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hL) hM

end QG.Scalar.Fields
