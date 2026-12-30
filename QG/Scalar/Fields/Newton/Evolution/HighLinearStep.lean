import QG.Scalar.Fields.Newton.Readings.HighLeading

/-! The centred physical action with its first variation evaluated on a supplied core column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "CoreJ" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ CoreJ

/-- After subtracting the scalar on the incident column and the first
variation on its core approximation, the rescaled action has a broad
representative of second-order size. -/
theorem HighExpansion.linear_step {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hv : BroadInputs (base c) (L ∘ φ) R D v)
    (u : ℕ → CoreJ) (hu : BroadInputs (base c) (L ∘ φ) R D (fun n => (u n).val))
    (hCut : ∀ k m : ℕ, ∀ᶠ n in atTop,
      (E).graphBound m (v n - (u n).val) (((L (φ n))^k)⁻¹ * D n))
    (ξ : ℝ) (hξ : 0 < ξ) (k : ℕ) :
    ∃ w : ℕ → completedHilbert.E,
      BroadInputs (base c) (L ∘ φ) R (fun n => L (φ n)^(-1+ξ) * R n * D n) w ∧
      ∀ᶠ n in atTop,
        let l := L (φ n)
        let f := toAmp c (y (φ n) (s n))
        let V : Unitary completedHilbert completedHilbert :=
          pulseLabFrame (base c) completedSectors l (l • f)
        ‖l • T (φ n) (V (v n)) -
          ((l * t (φ n) f) • V (v n) + V ((B (φ n) (s n) (u n)).val + w n))‖ ≤
          (l^k)⁻¹ * D n := by
  let l (n : ℕ) := L (φ n)
  let f (n : ℕ) := toAmp c (y (φ n) (s n))
  let a (n : ℕ) := t (φ n) (f n)
  let V (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (l n) (l n • f n)
  let A (n : ℕ) (s : ℝ) : EndJ :=
    let e : ℂ := ((L n)⁻¹ : ℝ)
    (t n (toAmp c (y n s)) : ℂ) • (1 : EndJ) + e • B n s
  have hTop := hL.comp hφ
  let p := 2*(k+4)
  have hp : 3 ≤ p := by dsimp [p]; omega
  obtain ⟨P, _, hP, hApprox⟩ := h.expansion p hp
  have hRest : HighOrder c I L 2 (fun n s => P n s - A n s) := by
    refine ((hP.lower (by decide : 2 ≤ 3) hL).add h.second hL).congr (.of_forall fun n s _ => ?_)
    change P n s - (A n s + (((L n)⁻¹ : ℝ) : ℂ)^2 • Q n s) +
      (((L n)⁻¹ : ℝ) : ℂ)^2 • Q n s = P n s - A n s
    abel
  let z (n : ℕ) : completedHilbert.E := ((P (φ n) (s n) - A (φ n) (s n)) (u n)).val
  let w (n : ℕ) : completedHilbert.E := l n • z n
  have hz : BroadInputs (base c) (L ∘ φ) R
      (fun n => (l n)^ξ * ((l n)⁻¹ * Real.sqrt (R n))^2 * D n) z :=
    hRest.inputs hL hφ hs hu hξ
  have hScaled (m : ℕ) :
      ∀ᶠ n in atTop, HighBall E m (R n) ((l n)^(-1+ξ) * R n * D n) (w n) := by
    filter_upwards [high_inputs_ball hz m, hv.1, hTop.eventually_gt_atTop 0] with n hz' hR hl
    have hl₀ : 0 < l n := hl
    have hBall := hz'.smul (l n : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hl₀.le] at hBall
    have hPrice : l n * ((l n)^ξ * ((l n)⁻¹ * Real.sqrt (R n))^2 * D n) =
        (l n)^(-1+ξ) * R n * D n := by
      rw [Real.rpow_add hl₀, Real.rpow_neg_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hR.1)]
      field_simp [hl₀.ne']
    rw [hPrice] at hBall
    exact hBall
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
      rwa [he]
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
    let b : completedHilbert.E := (B (φ n) (s n) (u n)).val
    let zPlus : completedHilbert.E := (l n)⁻¹ • b + z n
    have hZ : zPlus = (P (φ n) (s n) (u n)).val - a n • (u n).val := by
      have hzEq : z n = (P (φ n) (s n) (u n)).val -
          ((a n : ℂ) • (u n).val + (((l n)⁻¹ : ℝ) : ℂ) • b) := rfl
      dsimp only [zPlus]
      rw [hzEq, Complex.coe_smul, Complex.coe_smul]
      abel
    have hVZ : V n zPlus = V n (P (φ n) (s n) (u n)).val - a n • V n (u n).val := by
      rw [hZ, map_sub, map_real_smul (V n) (V n).continuous]
    have hJet' : ‖U (V n (u n).val) - V n zPlus‖ ≤ l n * δ := by
      rw [hApply, hVZ, sub_sub_sub_cancel_right]
      refine hJet.trans ?_
      rw [Real.rpow_one]
      calc
        _ ≤ l n * ((l n)^(k+4))⁻¹ * D n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hl₀.le) hD
        _ = _ := by ring
    have hVScale : l n • V n zPlus = V n (b + w n) := by
      rw [← map_real_smul (V n) (V n).continuous]
      congr 1
      dsimp only [zPlus, w]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hl₀.ne', one_smul]
    have hScale : l n • (U (V n (v n)) - V n zPlus) =
        l n • T (φ n) (V n (v n)) - ((l n * a n) • V n (v n) + V n (b + w n)) := by
      rw [hApply, smul_sub, smul_sub, ← mul_smul, hVScale]
      abel
    change ‖l n • T (φ n) (V n (v n)) - ((l n * a n) • V n (v n) + V n (b + w n))‖ ≤ _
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
