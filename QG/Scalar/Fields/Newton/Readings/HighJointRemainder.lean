import QG.Scalar.Fields.Newton.Readings.HighExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadApproximation
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! Joint-column control of the scaled third-order Taylor remainder. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

private theorem joint_column_ball {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {v : ℕ → Core} (hv : Einstein.JointColumn J L (fun n => (v n).val))
    (b : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, HighBall J b 1 (L n ^ ξ) (v n).val := by
  have hBound (m : ℕ) : ∀ᶠ n in atTop, (J).graphBound m (v n).val (L n ^ ξ) := by
    obtain ⟨A, hA, hGraph⟩ := hv.price hL m
    filter_upwards [hA ξ hξ, hGraph] with n hPrice hn
    obtain ⟨hAN, w, hw, hwN⟩ := hn
    rw [abs_of_nonneg hAN, zero_add] at hPrice
    exact ⟨w, hw, hwN.trans hPrice⟩
  have hOrders := (eventually_all_finset (Finset.range (b+1))).mpr (fun i _ => hBound i)
  filter_upwards [hOrders, hL.eventually_ge_atTop 1] with n hn hl
  obtain ⟨w, hw, hwN⟩ := hn 0 (Finset.mem_range.mpr (Nat.zero_lt_succ b))
  have hZero := (powerZero J (v n).val w).mp (by simpa only [Nat.cast_zero] using hw)
  refine ⟨by rwa [hZero], fun i hi => ?_⟩
  obtain ⟨z, hz, hzN⟩ := hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨z, hz, hzN.trans ?_⟩
  rw [one_pow, mul_one]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hl) _) (by norm_num)

/-- The physical action after removal of the fixed Taylor jet, multiplied by
the cube of the scale, admits joint columns to arbitrary Hilbert accuracy. -/
theorem HighExpansion.joint_remainder {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L (fun n => y n (s n)))
    {v : ℕ → Core} (hv : Einstein.JointColumn J L (fun n => (v n).val)) :
    BroadApproxColumn J L (fun n =>
      let l := L n
      let f := toAmp c (y n (s n))
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors l (l • f)
      let e : ℂ := (l⁻¹ : ℝ)
      let A := (t n f : ℂ) • (1 : EndJ) + e • B n (s n) + e^2 • Q n (s n)
      (l : ℂ)^3 • (V.symm (T n (V (v n).val)) - (A (v n)).val)) := by
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n (s n)))
  let A (n : ℕ) : EndJ :=
    let e : ℂ := ((L n)⁻¹ : ℝ)
    (t n (toAmp c (y n (s n))) : ℂ) • (1 : EndJ) + e • B n (s n) + e^2 • Q n (s n)
  intro p hp
  obtain ⟨k, hk⟩ := exists_nat_ge (p+5)
  have hk₃ : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  obtain ⟨P, _, hOrder, hApprox⟩ := h.expansion k hk₃
  let u (n : ℕ) : completedHilbert.E := (L n : ℂ)^3 • ((P n (s n) - A n) (v n)).val
  refine ⟨u, ?_, ?_⟩
  · intro m ξ hξ
    obtain ⟨b, hb⟩ := hOrder m
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hb (ξ/2) (half_pos hξ), joint_column_ball hL hv b (half_pos hξ),
      hs, hL.eventually_ge_atTop 1] with n hPrice hBall hn hl
    have hl₀ := zero_lt_one.trans_le hl
    have hOut : HighBall J m 1 (L n ^ (ξ/2) * ((L n)⁻¹)^3 * L n ^ (ξ/2))
        ((P n (s n) - A n) (v n)).val := by
      simpa only [Real.sqrt_one, mul_one] using
        hPrice (s n) hn J 1 (Or.inr ⟨rfl, rfl⟩)
          (Real.one_le_rpow hl (by norm_num)) (v n) hBall
    have hScaled := (hOut.smul ((L n : ℂ)^3)).graph m le_rfl
    have hCost : ‖(L n : ℂ)^3‖ * (L n ^ (ξ/2) * ((L n)⁻¹)^3 * L n ^ (ξ/2)) = L n ^ ξ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
      calc
        _ = (L n ^ 3 * ((L n)⁻¹)^3) * (L n ^ (ξ/2) * L n ^ (ξ/2)) := by ring
        _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hl₀.ne', one_pow, one_mul,
          ← Real.rpow_add hl₀, add_halves]
    simpa only [u, hCost, one_pow, mul_one] using hScaled
  · have hNear := hApprox id tendsto_id s hs hy (fun _ => 1) L v
      (broad_joint_inputs c hL hv) 1 one_pos
    change (∀ᶠ n in atTop, ‖T n (V n (v n).val) - V n (P n (s n) (v n)).val‖ ≤
      L n ^ (1 : ℝ) * ((L n)⁻¹ * Real.sqrt 1)^k * L n) at hNear
    filter_upwards [hNear, hL.eventually_ge_atTop 1] with n hn hl
    have hl₀ := zero_lt_one.trans_le hl
    rw [Real.sqrt_one, mul_one, Real.rpow_one] at hn
    change ‖(L n : ℂ)^3 • ((V n).symm (T n (V n (v n).val)) - (A n (v n)).val) -
      (L n : ℂ)^3 • ((P n (s n) (v n)).val - (A n (v n)).val)‖ ≤ L n ^ (-p)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, ← (V n).norm_map (_ - _),
      map_sub, (V n).apply_symm_apply, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    calc
      _ = L n ^ 5 * ((L n)⁻¹)^k := by ring
      _ = L n ^ ((5 : ℝ) - (k : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast (L n) k, ← Real.rpow_neg hl₀.le,
          ← Real.rpow_natCast (L n) 5, ← Real.rpow_add hl₀]
        norm_num [sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith)

end QG.Scalar.Fields
