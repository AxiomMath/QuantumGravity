import QG.Scalar.Scattering.Radial.OccupationLogMass
import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

/-! Invariant packet amplitudes have exactly the Cartesian L² normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem ae_shell_leg_ne_zero (n : ℕ) :
    ∀ᵐ p : Shell n ∂volume, ∀ i, p i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  change ∀ᵐ p : Shell n ∂Measure.pi (fun _ : Fin n => (volume : Measure Space3)), p i ≠ 0
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae Boson.ae_momentum_ne_zero

theorem ae_shell_massShell (c : Constants) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ p : Shell n ∂volume, massShell p := by
  filter_upwards [ae_shell_leg_ne_zero n, ae_timelike_freeTotal c hn] with p hp htime
  refine ⟨hp, invariantMass_pos_of_future _ ?_⟩
  have ht : freeTotal c.hbar p = c.hbar • total p := by
    simp [freeTotal, total, nullVec, Finset.smul_sum]
  rw [ht] at htime
  change ‖c.hbar • (total p).2‖ < c.hbar * (total p).1 at htime
  rw [norm_smul, Real.norm_of_nonneg c.quantum.le, mul_lt_mul_iff_right₀ c.quantum] at htime
  exact htime

theorem onShell_mul_jac_sq (c : Constants) {n : ℕ} {p : Shell n} (hp : ∀ i, p i ≠ 0) :
    onShell p * jac c p ^ 2 = (c.hbar ^ (3*n))⁻¹ := by
  unfold onShell jac
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, pow_mul, ← inv_pow]
  calc
    _ = ∏ _ : Fin n, (c.hbar ^ 3)⁻¹ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      let w := (2 * Real.pi)^3 * 2 * ‖p i‖
      have hw : 0 < w := by dsimp [w]; positivity [norm_pos_iff.mpr (hp i)]
      change w⁻¹ * (Real.sqrt (w / c.hbar^3))^2 = (c.hbar^3)⁻¹
      rw [Real.sq_sqrt (div_nonneg hw.le (pow_nonneg c.quantum.le _)), div_eq_mul_inv,
        ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    _ = _ := by simp

theorem lintegral_occupationPacketMeasure_cartesian (c : Constants) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, ENNReal.ofReal (jac c p ^ 2) * F (c.hbar⁻¹ • p) ∂occupationPacketMeasure n) =
      ∫⁻ k, F k := by
  have hscale : Measurable (fun p : Shell (2+n) => c.hbar⁻¹ • p) := measurable_const_smul _
  have hdim : Module.finrank ℝ (Shell (2+n)) = 3 * (2+n) := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  have hW : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hJ : Measurable (fun p : Shell (2+n) => ENNReal.ofReal (jac c p ^ 2)) := by
    unfold jac
    fun_prop
  let C := ENNReal.ofReal ((c.hbar ^ (3*(2+n)))⁻¹)
  have hscaleIntegral :
      (∫⁻ p, F (c.hbar⁻¹ • p)) = ENNReal.ofReal (c.hbar ^ (3*(2+n))) * ∫⁻ k, F k := by
    rw [← lintegral_map hF hscale, Measure.map_addHaar_smul volume (inv_ne_zero c.quantum.ne'),
      lintegral_smul_measure, smul_eq_mul, hdim, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg c.quantum.le _)]
  calc
    _ = ∫⁻ p : Shell (2+n), ENNReal.ofReal (onShell p) *
        (ENNReal.ofReal (jac c p ^ 2) * F (c.hbar⁻¹ • p)) :=
      lintegral_withDensity_eq_lintegral_mul _ hW (hJ.mul (hF.comp hscale))
    _ = C * ∫⁻ p : Shell (2+n), F (c.hbar⁻¹ • p) := by
      have hcomp : Measurable (fun p : Shell (2+n) => F (c.hbar⁻¹ • p)) := hF.comp hscale
      rw [← lintegral_const_mul'' C hcomp.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [ae_shell_leg_ne_zero (2+n)] with p hp
      have hw : 0 ≤ onShell p := Finset.prod_nonneg fun _ _ => by unfold legMeasure; positivity
      rw [← mul_assoc, ← ENNReal.ofReal_mul hw, onShell_mul_jac_sq c hp]
    _ = _ := by
      rw [hscaleIntegral, ← mul_assoc]
      change (ENNReal.ofReal (c.hbar ^ (3*(2+n)))⁻¹ *
        ENNReal.ofReal (c.hbar ^ (3*(2+n)))) * _ = _
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg c.quantum.le _)),
        inv_mul_cancel₀ (pow_ne_zero _ c.quantum.ne'), ENNReal.ofReal_one, one_mul]

end QG.Scalar.Scattering
