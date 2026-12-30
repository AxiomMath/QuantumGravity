import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
import QG.Scalar.Dynamics.Einstein.Fluctuations.UncutOscillator
import QG.Scalar.Dynamics.Einstein.Fluctuations.OscillatorLabel
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Fields.Transfers.MovingCoherentEnergyStep
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion

/-! The free Hamiltonian RMS on the displaced and physically dilated column. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_insertion)
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private tiny_energy_scale from QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- The one-particle free-energy mean in the original energy coordinates. -/
private theorem oscillator_mean (c : Constants) {y : Amp} (hy : Amplitude y) :
    (pairAmp (toAmp c y) (weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y))).re =
      normAmp y ^ 2 := by
  have he : pairAmp (toAmp c y) (weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y)) =
      pairAmp y y := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    apply Finset.sum_congr rfl
    intro i _
    let r := Real.sqrt (c.hbar * ‖k‖)
    have hω : 0 < c.hbar * ‖k‖ := mul_pos c.quantum (norm_pos_iff.mpr hk)
    have hr : 0 < r := Real.sqrt_pos.2 hω
    have hs : r * r = c.hbar * ‖k‖ := by rw [← pow_two, Real.sq_sqrt hω.le]
    simp only [toAmp, weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, map_mul, Complex.conj_ofReal]
    change ((r⁻¹ : ℝ) : ℂ) * conj (y k i) *
      ((↑(c.hbar * ‖k‖) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * y k i)) =
      conj (y k i) * y k i
    rw [← hs, Complex.ofReal_mul, Complex.ofReal_inv]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [he, pair_norm_sq hy, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem oscillator_mean_smul (c : Constants) (L : ℝ) {y : Amp} (hy : Amplitude y) :
    (pairAmp (L • toAmp c y) (weightAmp (fun k => c.hbar * ‖k‖) (L • toAmp c y))).re =
      L ^ 2 * normAmp y ^ 2 := by
  rw [weightAmp_real_smul]
  change (pairAmp ((L : ℂ) • toAmp c y) ((L : ℂ) • weightAmp _ (toAmp c y))).re = _
  rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, oscillator_mean c hy]

/-- After physical dilation, a coherent displacement of strength (L)
has free-energy centre (L|y|^2). Only the polynomially weighted linear
Stone label enters the uniform RMS error. -/
theorem ordinary_displaced_oscillator_rms (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hPos : ∀ n, 0 < L n)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (y : ℕ → Amp) (hy : ∀ n, X 2 (y n)) (hg : ∀ n, Amplitude (toAmp c (y n)))
    (hBudget : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (y n) ≤ D * L n ^ (1/4 : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      rms x.F.energy (x.F.scaling (L n) (S.displacement (L n • toAmp c (y n)) (v n)))
        (L n * normAmp (y n) ^ 2) (L n * ε) := by
  intro ε hε
  let g (n : ℕ) := toAmp c (y n)
  let ω (k : Space3) := c.hbar * ‖k‖
  let q (n : ℕ) := Complex.I • weightAmp ω (g n)
  have hω (n : ℕ) := (oscillator_label c (hy n)).1
  have hq (n : ℕ) := (oscillator_label c (hy n)).2.1
  obtain ⟨A, hA, hGraph⟩ := hv 1 (1/4) (by norm_num)
  obtain ⟨D₀, hD₀, hY⟩ := hBudget
  let B := 2 * Real.sqrt c.hbar * D₀
  have hB : 0 ≤ B := by unfold B; positivity
  have hPrice : ∀ᶠ n in atTop,
      normAmp (weightAmp (jointLabelWeight 1) (q n)) ≤ B * L n ^ (1/4 : ℝ) := by
    filter_upwards [hY] with n hn
    rw [show B = _ * D₀ from rfl, mul_assoc]
    exact (oscillator_label c (hy n)).2.2.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  obtain ⟨C, hC, hInsertion⟩ := ordinary_linear_joint_insertion S c.quantum 0
  let K := A + C * B * A
  have hDecay : Tendsto (fun n => K * L n ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hL).const_mul K
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)), hGraph, hPrice,
    hDecay.eventually (gt_mem_nhds hε)] with n hOne hn hnq hSmall
  let ℓ := L n

  let D := S.displacement (ℓ • g n)
  let V := x.F.scaling ℓ
  let a := normAmp (y n) ^ 2
  let R := ℓ ^ (1/4 : ℝ)
  have hℓ : 0 < ℓ := hPos n
  have hR : 0 ≤ R := Real.rpow_nonneg hℓ.le _
  obtain ⟨z, hz, hzN⟩ := hn
  obtain ⟨e, we, he, hwe, heN⟩ := S.energy_jointPower c.quantum zero_le_one 0 hz
  have heB : ‖e‖ ≤ A * R := by
    have hew : e = we := (powerZero (S.jointEnergy c.hbar 1) _ _).mp
      (by simpa only [Nat.cast_zero] using hwe)
    rw [← hew] at heN
    exact heN.trans hzN

  have hq₀ : Amplitude (q n) := amplitude_smul _ (hω n)
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hq₀
  obtain ⟨l, hl, w, hw, hwN⟩ := hInsertion hq₀ (by simpa only [Nat.zero_add] using hq n) hX hz
  have hlB : ‖l‖ ≤ (C * B * A) * ℓ ^ (1/2 : ℝ) := by
    have hlw : l = w := (powerZero (S.jointEnergy c.hbar 1) _ _).mp
      (by simpa only [Nat.cast_zero] using hw)
    rw [← hlw] at hwN
    calc
      _ ≤ (C * normAmp (weightAmp (jointLabelWeight 1) (q n))) * ‖z‖ := hwN
      _ ≤ (C * (B * R)) * (A * R) := mul_le_mul
        (mul_le_mul_of_nonneg_left hnq hC.le) hzN (norm_nonneg _)
        (mul_nonneg hC.le (mul_nonneg hB hR))
      _ = (C * B * A) * ℓ ^ (1/2 : ℝ) := by
        have hRR : R * R = ℓ ^ (1/2 : ℝ) := by
          dsimp only [R]
          rw [← Real.rpow_add hℓ]
          congr 1
          norm_num
        rw [← hRR]
        ring

  have hWeightedEnergy : Amplitude (weightAmp ω (ℓ • g n)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hω n) ℓ
  have hqScale : Complex.I • weightAmp ω (ℓ • g n) = ℓ • q n := by
    rw [weightAmp_real_smul, smul_comm]
  have hJoint : Amplitude (weightAmp (jointLabelWeight 1)
      (Complex.I • weightAmp ω (ℓ • g n))) := by
    rw [hqScale, weightAmp_real_smul]
    exact line_valid (hq n) ℓ
  obtain ⟨Y, hY⟩ := ordinaryStone_exists S (line_valid hq₀ ℓ)
  have hY' : Stone Y (fun t => S.displacement (t • (Complex.I • weightAmp ω (ℓ • g n)))) := by
    simpa only [hqScale] using hY
  have hl' := ordinary_graph_real_smul S ℓ hX hY hl
  have hD := uncut_free_graph_displacement c.quantum S (line_valid (hg n) ℓ)
    hWeightedEnergy hJoint hY' (by simpa only [Nat.cast_one] using hz) he hl'
  rw [oscillator_mean_smul c ℓ (Geometry.Dirichlet.amplitude_norm_of_X (hy n)).1] at hD
  have hD' : Graph x.F.energy.operator (D (v n))
      (D (e + ℓ • l + (ℓ ^ 2 * a) • v n)) := by
    rw [hF]
    exact hD
  have hV := tiny_energy_scale S hF hℓ hD'
  have hRes : ℓ⁻¹ • V (D (e + ℓ • l + (ℓ ^ 2 * a) • v n)) -
      (ℓ * a) • V (D (v n)) = V (D (ℓ⁻¹ • e + l)) := by
    have hd : ℓ⁻¹ • (e + ℓ • l + (ℓ ^ 2 * a) • v n) = ℓ⁻¹ • e + l + (ℓ * a) • v n := by
      rw [smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul,
        show ℓ⁻¹ * (ℓ ^ 2 * a) = ℓ * a by field_simp]
    rw [← map_real_smul V V.continuous, ← map_real_smul D D.continuous, hd,
      map_add, map_add, map_real_smul D D.continuous, map_real_smul V V.continuous, add_sub_cancel_right]
  refine ⟨_, hV, ?_⟩
  change ‖ℓ⁻¹ • V (D (e + ℓ • l + (ℓ ^ 2 * a) • v n)) -
    (ℓ * a) • V (D (v n))‖ < ℓ * ε
  rw [hRes, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hePrice : ℓ⁻¹ * ‖e‖ ≤ A * ℓ ^ (1/2 : ℝ) := by
    calc
      _ ≤ ‖e‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hOne)
      _ ≤ A * R := heB
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)) hA
  have hPower : ℓ * ℓ ^ (-(1/2) : ℝ) = ℓ ^ (1/2 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ℓ]
    rw [← Real.rpow_add hℓ]
    congr 1
    norm_num
  calc
    _ ≤ ℓ⁻¹ * ‖e‖ + ‖l‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le)] using norm_add_le (ℓ⁻¹ • e) l
    _ ≤ K * ℓ ^ (1/2 : ℝ) := (add_le_add hePrice hlB).trans_eq (by
      change _ = (A + C * B * A) * ℓ ^ (1/2 : ℝ)
      rw [add_mul])
    _ = ℓ * (K * ℓ ^ (-(1/2) : ℝ)) := by rw [mul_left_comm ℓ K, hPower]
    _ < ℓ * ε := mul_lt_mul_of_pos_left hSmall hℓ

end QG.Scalar.Dynamics.Einstein
