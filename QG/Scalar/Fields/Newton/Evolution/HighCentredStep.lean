import QG.Scalar.Fields.Newton.Evolution.HighIncidentCut
import QG.Scalar.Fields.Newton.Readings.HighLeading

/-! The rescaled centred physical action on a broad incident column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "EndJ" => Module.End ℂ (movingEnergyCore J)

/-- The scaled centred action on the original incident column has a broad
representative in its laboratory frame, with the same free spectral radius. -/
theorem HighExpansion.step {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hv : BroadInputs (base c) (L ∘ φ) R D v) (k : ℕ) :
    ∃ w : ℕ → completedHilbert.E,
      BroadInputs (base c) (L ∘ φ) R (fun n => L (φ n)^(45/100:ℝ) * D n) w ∧
      ∀ᶠ n in atTop,
        let l := L (φ n)
        let f := toAmp c (y (φ n) (s n))
        let V : Unitary completedHilbert completedHilbert := pulseLabFrame (base c) completedSectors l (l • f)
        ‖l • T (φ n) (V (v n)) - ((l * t (φ n) f) • V (v n) + V (w n))‖ ≤ (l^k)⁻¹ * D n := by
  let l (n : ℕ) := L (φ n)
  let f (n : ℕ) := toAmp c (y (φ n) (s n))
  let a (n : ℕ) := t (φ n) (f n)
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (l n) (l n • f n)
  have hTop := hL.comp hφ
  obtain ⟨u, hu, _, hCut⟩ := high_incident_cut hTop hv (ε := 1) zero_lt_one
  let p := 2*(k+4)
  have hp : 3 ≤ p := by dsimp [p]; omega
  obtain ⟨P, _, hP, hApprox⟩ := h.expansion p hp
  let z (n : ℕ) := ((P (φ n) (s n) - (a n : ℂ) • (1 : EndJ)) (u n)).val
  let w (n : ℕ) := l n • z n
  have hz : BroadInputs (base c) (L ∘ φ) R
      (fun n => (l n)^(1/8:ℝ) * ((l n)⁻¹ * Real.sqrt (R n))^1 * D n) z :=
    (h.centered hL hP).1.inputs hL hφ hs hu (by norm_num)
  have hScaled (m : ℕ) : ∀ᶠ n in atTop, HighBall E m (R n) ((l n)^(45/100:ℝ)*D n) (w n) := by
    filter_upwards [high_inputs_ball hz m, hv.1, hTop.eventually_ge_atTop 1] with n hz' hR hOne
    have hl : 1 ≤ l n := hOne
    have hl₀ := zero_lt_one.trans_le hl
    have hD := (norm_nonneg _).trans hR.2.2
    have hRoot : Real.sqrt (R n) ≤ (l n)^(1/4:ℝ) := by
      rw [Real.sqrt_le_left (Real.rpow_nonneg hl₀.le _), ← Real.rpow_two, ← Real.rpow_mul hl₀.le]
      exact hR.2.1.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    have hPrice : l n * ((l n)^(1/8:ℝ) * ((l n)⁻¹ * Real.sqrt (R n))^1 * D n) ≤
        (l n)^(45/100:ℝ) * D n := calc
      _ = (l n)^(1/8:ℝ) * Real.sqrt (R n) * D n := by
        rw [pow_one]
        field_simp [hl₀.ne']
      _ ≤ (l n)^(1/8:ℝ) * (l n)^(1/4:ℝ) * D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot (Real.rpow_nonneg hl₀.le _)) hD
      _ ≤ _ := by
        rw [← Real.rpow_add hl₀]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) hD
    have hBall := hz'.smul (l n : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hl₀.le] at hBall
    exact (hBall.mono (zero_le_one.trans hR.1) hPrice : HighBall E m (R n) _ (w n))
  refine ⟨w, ⟨?_, fun m => (hScaled m).mono fun _ hn => hn.graph m le_rfl⟩, ?_⟩
  · filter_upwards [hv.1, hScaled 0] with n hn hBall
    exact ⟨hn.1, hn.2.1, hBall.norm⟩
  · filter_upwards [hCut (k+4) 0, hApprox φ hφ s hs hy R D u hu 1 zero_lt_one,
      hφ.eventually (h.op 1 zero_lt_one), hφ.eventually (h.scalar_price hL 1 zero_lt_one),
      hs, hv.1, hTop.eventually_ge_atTop 2] with n hCut' hJet hOp hScalar hDate hR hTwo
    have hl : 1 ≤ l n := (by norm_num : (1:ℝ) ≤ 2).trans hTwo
    have hl₀ := zero_lt_one.trans_le hl
    have hD := (norm_nonneg _).trans hR.2.2
    let δ := ((l n)^(k+4))⁻¹ * D n
    have hMove : ‖v n - (u n).val‖ ≤ δ := by
      obtain ⟨e, he, hEN⟩ := hCut'
      rw [Nat.cast_zero, powerZero] at he
      rw [he]
      exact hEN
    have hRle : R n ≤ l n := hR.2.1.trans
      ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (41/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    have hSq : ((l n)⁻¹ * Real.sqrt (R n))^2 ≤ (l n)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hR.1)]
      exact (mul_le_mul_of_nonneg_left hRle (sq_nonneg _)).trans_eq (by field_simp [hl₀.ne'])
    have hPower : ((l n)⁻¹ * Real.sqrt (R n))^p ≤ ((l n)^(k+4))⁻¹ := by
      dsimp only [p]
      rw [pow_mul, ← inv_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hSq _
    have hOp' : ‖T (φ n)‖ ≤ l n := by
      simpa only [abs_of_nonneg (norm_nonneg _), zero_add, Real.rpow_one] using hOp
    have hScalar' : |a n| ≤ l n := by simpa only [Real.rpow_one] using hScalar (s n) hDate
    let U : Op completedHilbert := T (φ n) - (a n : ℂ) • 1
    have hApply (x : completedHilbert.E) : U x = T (φ n) x - a n • x := by
      simp only [U, sub_apply, smul_apply, one_apply_eq_self, Complex.coe_smul]
    have hU (x : completedHilbert.E) : ‖U x‖ ≤ (2*l n)*‖x‖ := by
      rw [hApply]
      calc
        _ ≤ ‖T (φ n) x‖ + ‖a n • x‖ := norm_sub_le _ _
        _ ≤ l n * ‖x‖ + l n * ‖x‖ := add_le_add
          (((T (φ n)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hOp' (norm_nonneg _)))
          (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hScalar' (norm_nonneg _))
        _ = _ := by ring
    have hMove' : ‖U (V n (v n)) - U (V n (u n).val)‖ ≤ (2*l n)*δ := by
      rw [← map_sub, ← map_sub]
      exact (hU _).trans (mul_le_mul_of_nonneg_left ((V n).norm_map _ |>.trans_le hMove) (by positivity))
    have hVZ : V n (z n) = V n (P (φ n) (s n) (u n)).val - a n • V n (u n).val := by
      have hzEq : z n = (P (φ n) (s n) (u n)).val - (a n : ℂ) • (u n).val := rfl
      rw [hzEq, map_sub, map_smul, Complex.coe_smul]
    have hJet' : ‖U (V n (u n).val) - V n (z n)‖ ≤ l n * δ := by
      rw [hApply, hVZ, sub_sub_sub_cancel_right]
      refine hJet.trans ?_
      rw [Real.rpow_one]
      calc
        _ ≤ l n * ((l n)^(k+4))⁻¹ * D n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hl₀.le) hD
        _ = _ := by ring
    have hScale : l n • (U (V n (v n)) - V n (z n)) =
        l n • T (φ n) (V n (v n)) - ((l n * a n) • V n (v n) + V n (w n)) := by
      rw [hApply, smul_sub, smul_sub, ← mul_smul, show w n = l n • z n from rfl,
        map_real_smul (V n) (V n).continuous]
      abel
    change ‖l n • T (φ n) (V n (v n)) - ((l n * a n) • V n (v n) + V n (w n))‖ ≤ _
    rw [← hScale, norm_smul, Real.norm_of_nonneg hl₀.le]
    calc
      _ ≤ l n * ((2*l n)*δ + l n*δ) := mul_le_mul_of_nonneg_left
        ((norm_sub_le_norm_sub_add_norm_sub _ (U (V n (u n).val)) _).trans (add_le_add hMove' hJet')) hl₀.le
      _ = (3*((l n)^2)⁻¹) * (((l n)^k)⁻¹*D n) := by
        dsimp only [δ]
        rw [pow_add (l n) k 4]
        field_simp [hl₀.ne']
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity)
        (by
          apply (mul_inv_le_iff₀ (pow_pos hl₀ 2)).mpr
          rw [one_mul]
          exact (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hTwo 2))

end QG.Scalar.Fields
