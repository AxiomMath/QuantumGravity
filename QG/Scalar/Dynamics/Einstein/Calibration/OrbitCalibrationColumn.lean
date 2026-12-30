import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns

/-! The joint graph bounds of a fixed-order calibration coefficient. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {I : Set ℝ} {L s : ℕ → ℝ}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- At unit joint radius, scaling an order-`k` coefficient by `L^k`
preserves the joint column bounds. -/
theorem orbit_calibration_column_scaled {k : ℕ} {A : ℕ → ℝ → EndJ} {v : ℕ → Core}
    (hA : HighOrder c I L k A) (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hL : Tendsto L atTop atTop) (hv : JointColumn J L (fun n => (v n).val)) :
    JointColumn J L (fun n => ((L n:ℂ)^k) • (A n (s n) (v n)).val) := by
  intro m p hp
  obtain ⟨b, hb⟩ := hA m
  have hpHalf := half_pos hp
  choose C hC hAt using fun i => hv i (p/2) hpHalf
  let orders := Finset.range (b+1)
  let K := ∑ i ∈ orders, C i
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hC i)
  have hReady := (eventually_all_finset orders).mpr (fun i _ => hAt i)
  refine ⟨2*K, mul_nonneg (by norm_num) hK, ?_⟩
  filter_upwards [hReady, hb (p/2) hpHalf, hs, hL.eventually_ge_atTop 1]
    with n hReady hAction hsn hl
  have hl₀ := zero_lt_one.trans_le hl
  let D := K*(L n)^(p/2)
  have hD : 0 ≤ D := mul_nonneg hK (Real.rpow_nonneg hl₀.le _)
  have hBound (i : ℕ) (hi : i ≤ b) : (J).graphBound i (v n).val D := by
    have hi' : i ∈ orders := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hPrice : C i ≤ K := Finset.single_le_sum (fun j _ => hC j) hi'
    obtain ⟨z, hz, hzN⟩ := hReady i hi'
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg hl₀.le _))⟩
  have hBall : HighBall J b 1 D (v n).val := by
    constructor
    · obtain ⟨z, hz, hzN⟩ := hBound 0 (Nat.zero_le b)
      rw [Nat.cast_zero, powerZero] at hz
      rwa [hz]
    · intro i hi
      obtain ⟨z, hz, hzN⟩ := hBound i hi
      refine ⟨z, hz, hzN.trans ?_⟩
      rw [one_pow, mul_one]
      linarith only [hD]
  have hOut := hAction (s n) hsn J 1 (.inr ⟨rfl, rfl⟩)
    (Real.one_le_rpow hl (by norm_num)) (v n) hBall
  have hScale : ‖(L n:ℂ)^k‖ * ((L n)^(p/2) * ((L n)⁻¹ * Real.sqrt 1)^k * D) =
      K*(L n)^p := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le, Real.sqrt_one, mul_one]
    calc
      _ = ((L n)^k * ((L n)⁻¹)^k) * (K * ((L n)^(p/2) * (L n)^(p/2))) := by
        dsimp only [D]
        ring
      _ = _ := by
        rw [← mul_pow, mul_inv_cancel₀ hl₀.ne', one_pow, one_mul,
          ← Real.rpow_add hl₀, add_halves]
  have hGraph := (hOut.smul ((L n:ℂ)^k)).graph m le_rfl
  rw [hScale] at hGraph
  simpa only [one_pow, mul_one, mul_assoc] using hGraph

/-- An order-zero coefficient acts on joint columns at their original scale. -/
theorem orbit_calibration_column {A : ℕ → ℝ → EndJ} {v : ℕ → Core}
    (hA : HighOrder c I L 0 A) (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hL : Tendsto L atTop atTop) (hv : JointColumn J L (fun n => (v n).val)) :
    JointColumn J L (fun n => (A n (s n) (v n)).val) := by
  simpa only [pow_zero, one_smul] using orbit_calibration_column_scaled hA hs hL hv

end QG.Scalar.Dynamics.Einstein
