import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierPowerEnergy
import QG.Witness.SpectralStock

/-! The original shell law reduces the free-energy moment to a number
moment and one weighted occupation moment. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition Witness QG.Scalar.Geometry.PriorGaussian
open private sum_pow_le_card_pow_mul_sum from QG.Scalar.Geometry.Normalization.PriorGaussianCarrierPowerEnergy

set_option autoImplicit false

/-- The occupation measure counts each original momentum once on each
Cartesian shell with its full spin coordinate and normal-state weights. -/
def weightedOccupation {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) (ρ : State H)
    (ω : Space3 → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' i : WaveIndex, ∫⁻ k : Shell i.1,
    ENNReal.ofReal (∑ l : Fin i.1, ω (k l))
      ∂weight (waveMeasure i) (fun k => F.wave i.1 (ρ.vec j) k i.2)

private theorem shell_energy_absMoment_le {ħ : ℝ} (hħ : 0 ≤ ħ) (d n : ℕ) (k : Shell n) :
    |(freeTotal ħ k).1| ^ (d + 1) ≤
      (n : ℝ) ^ (2 * (d + 1) + 1) + ∑ i : Fin n, (ħ * ‖k i‖) ^ (2 * (d + 1)) := by
  let w (i : Fin n) := ħ * ‖k i‖
  have hw (i : Fin n) : 0 ≤ w i := mul_nonneg hħ (norm_nonneg _)
  rw [freeTotal_time, abs_of_nonneg (Finset.sum_nonneg fun i _ => hw i)]
  change (∑ i, w i) ^ (d + 1) ≤ _
  refine (sum_pow_le_card_pow_mul_sum w hw d).trans ?_
  rw [Finset.mul_sum]
  have hsum : (n : ℝ) ^ (2 * (d + 1) + 1) + ∑ i, w i ^ (2 * (d + 1)) =
      ∑ i : Fin n, (((n : ℝ) ^ (d + 1)) ^ 2 + (w i ^ (d + 1)) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← pow_mul, show (d + 1) * 2 = 2 * (d + 1) by omega, pow_succ, mul_comm]
    simp only [← pow_mul, show (d + 1) * 2 = 2 * (d + 1) by omega]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg ((n : ℝ) ^ (d + 1) - w i ^ (d + 1)),
      mul_nonneg (pow_nonneg (Nat.cast_nonneg n) (d + 1)) (pow_nonneg (hw i) (d + 1))]

/-- One weighted first occupation moment and an ordinary number moment
bound the absolute free-energy moment on the very same normal state. -/
theorem state_absEnergyMoment_le_weightedOccupation {H : Hilbert} {ħ : ℝ}
    (F : Fock H ħ) (hħ : 0 ≤ ħ) (ρ : State H) (d : ℕ) :
    (∫⁻ e, ENNReal.ofReal (|e| ^ (d + 1)) ∂stateLaw ρ F.energy) ≤
      (∫⁻ e, ENNReal.ofReal (e ^ (2 * (d + 1) + 1)) ∂stateLaw ρ F.number) +
        weightedOccupation F ρ (fun k => (ħ * ‖k‖) ^ (2 * (d + 1))) := by
  have he : Measurable (fun e : ℝ => ENNReal.ofReal (|e| ^ (d + 1))) := by fun_prop
  have hn : Measurable (fun e : ℝ => ENNReal.ofReal (e ^ (2 * (d + 1) + 1))) := by fun_prop
  simp only [stateLaw, weightedOccupation]
  rw [lintegral_sum_measure, lintegral_sum_measure, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [fock_energy_shellMoment F _ he, fock_number_shellMoment F _ hn, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro k
  dsimp only
  rw [← ENNReal.ofReal_add (pow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ => pow_nonneg (mul_nonneg hħ (norm_nonneg _)) _)]
  exact ENNReal.ofReal_le_ofReal (shell_energy_absMoment_le hħ d i.1 k)

end QG.Scalar.Integration
