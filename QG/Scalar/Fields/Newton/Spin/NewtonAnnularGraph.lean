import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
import QG.Boson.GraphCore

/-! First energy graph control of active annular occupations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral

set_option autoImplicit false

private theorem newton_annular_energy {V : Set Space3} {h γ : ℝ} (hh : 0 < h)
    (hActive : ∀ k ∈ V, γ ≤ h * ‖k‖) {n s : ℕ} {k : Shell n}
    (hk : k ∈ trialActiveCountEvent V n s) :
    (s : ℝ) * γ ≤ (freeTotal h k).1 := by
  have hs : (trialActiveLegs V k).card = s := hk
  rw [freeTotal_time]
  calc
    _ = ∑ a ∈ trialActiveLegs V k, γ := by rw [Finset.sum_const, nsmul_eq_mul, hs]
    _ ≤ ∑ a ∈ trialActiveLegs V k, h * ‖k a‖ := by
      exact Finset.sum_le_sum fun a ha => hActive _ (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a, h * ‖k a‖ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

variable {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
variable {V : Set Space3} (hV : MeasurableSet V) {γ : ℝ} (hγ : 0 < γ)
variable (hActive : ∀ k ∈ V, γ ≤ h * ‖k‖)
variable {v y : H.E} (hy : Graph ((S.fock h).energy.power 1) v y)

include hh hγ hActive hy in
/-- On each annular occupation the shifted energy controls the active count. -/
theorem newton_annular_graph (s d : ℕ) :
    (1+(s : ℝ)) * ‖trialAnnularProjection (S.fock h) hV s d v‖ ≤
      (1+γ⁻¹) * ‖trialAnnularProjection (S.fock h) hV s d y‖ := by
  let C := 1+γ⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let n := s+d
  let A := trialActiveCountEvent V n s
  have hA : MeasurableSet A := trialActiveCountEvent_measurable hV n s
  have hf : Measurable (fun e : ℝ => ((1+e : ℝ) : ℂ)) := by fun_prop
  have hGraph : Graph ((S.fock h).energy.mult (fun e : ℝ => ((1+e : ℝ) : ℂ))) v y := by
    simpa only [Spectrum.power, Real.rpow_one] using hy
  have hWave := ((S.energy_graph (hbar := h) hf v y).mp hGraph) n
  change (1+(s : ℝ)) * ‖trialAnnularProjection (S.fock h) hV s d v‖ ≤
    C * ‖trialAnnularProjection (S.fock h) hV s d y‖
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hC (norm_nonneg _))).mp
  simp only [mul_pow, trialAnnularProjection_norm_sq (S.fock h) hV]
  change (1+(s : ℝ)) ^ 2 * (sectorMass (S.wave n v)).real A ≤
    C ^ 2 * (sectorMass (S.wave n y)).real A
  rw [sectorMass_real (S.valid n v) hA, sectorMass_real (S.valid n y) hA,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((sectorMass_integrable (S.valid n v)).integrableOn.const_mul _)
    ((sectorMass_integrable (S.valid n y)).integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (s := A) hWave] with k hk hw
  let e := (freeTotal h k).1
  have he : (s : ℝ) * γ ≤ e := newton_annular_energy hh hActive hk
  have he₀ : 0 ≤ e := (by positivity : 0 ≤ (s : ℝ) * γ).trans he
  have hCount : (s : ℝ) ≤ γ⁻¹ * e := by
    have hInv := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hγ.le)
    rw [mul_comm (s : ℝ) γ, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hInv
    exact hInv
  have hWeight : 1+(s : ℝ) ≤ C * (1+e) := by
    dsimp only [C]
    nlinarith only [hCount, he₀, inv_nonneg.mpr hγ.le]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hSpin : S.wave n y k i = ((1+e : ℝ) : ℂ) * S.wave n v k i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hw i
  rw [hSpin, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hTerm := mul_le_mul_of_nonneg_right hWeight (norm_nonneg (S.wave n v k i))
  simpa only [mul_pow, mul_assoc] using pow_le_pow_left₀ (by positivity) hTerm 2

include hh hγ hActive hy in
/-- Finite sums of the active-count weighted squared norms are bounded by
the first shifted energy graph norm. -/
theorem newton_annular_graph_sum (Z : Finset (ℕ × ℕ)) :
    (∑ z ∈ Z, (1+(z.1 : ℝ)) * ‖trialAnnularProjection (S.fock h) hV z.1 z.2 v‖ ^ 2) ≤
      ((1+γ⁻¹) * ‖y‖) ^ 2 := by
  let P (z : ℕ × ℕ) := trialAnnularProjection (S.fock h) hV z.1 z.2
  let C := 1+γ⁻¹
  have hSum : (∑ z ∈ Z, ‖P z y‖ ^ 2) ≤ ‖y‖ ^ 2 := by
    have hs := (trialAnnularProjection_sq_summable (S.fock h) hV 0 y).sum_le_tsum Z
      (fun _ _ => sq_nonneg _)
    simpa only [Nat.add_zero, P] using
      hs.trans (trialAnnularProjection_sq_tsum_le (S.fock h) hV 0 y)
  change (∑ z ∈ Z, (1+(z.1 : ℝ)) * ‖P z v‖ ^ 2) ≤ (C * ‖y‖) ^ 2
  calc
    _ ≤ ∑ z ∈ Z, C ^ 2 * ‖P z y‖ ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hz := newton_annular_graph S hh hV hγ hActive hy z.1 z.2
      calc
        _ ≤ ((1+(z.1 : ℝ)) * ‖P z v‖) ^ 2 := by
          rw [mul_pow, pow_two (1+(z.1 : ℝ))]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (Nat.cast_nonneg z.1))) (sq_nonneg _)
        _ ≤ _ := by simpa only [mul_pow, P, C] using pow_le_pow_left₀ (by positivity) hz 2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left hSum (sq_nonneg _)

end QG.Scalar.Fields
