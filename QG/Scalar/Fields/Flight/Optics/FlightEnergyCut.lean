import QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer

/-! Infrared cutoff bounds for ordinary amplitudes and their weighted representatives. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (weighted_amplitude_of_X)

open private infraredCut infraredCutAmp toAmp_infraredCutAmp from QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve

set_option autoImplicit false

theorem flight_energy_cut (c : Constants) (N : ℕ) {v : Amp} (hv : Amplitude v) :
    let u := weightedAmp v (fun k => min ((N : ℝ) * Real.sqrt (c.hbar * ‖k‖)) 1)
    Amplitude u ∧ Amplitude (toAmp c u) ∧ normAmp u ≤ normAmp v ∧
    normAmp (toAmp c u) ≤ (N : ℝ) * normAmp v ∧
    (Amplitude (toAmp c v) → Amplitude (toAmp c (toAmp c u)) ∧
      normAmp (toAmp c u) ≤ normAmp (toAmp c v) ∧
      (0 < N → normAmp (v-u) ≤ (N : ℝ)⁻¹ * normAmp (toAmp c v))) := by
  intro u
  have hWeight {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ} {C : ℝ}
      (hm : Measurable w) (hb : ∀ k, |w k| ≤ C) :
      Amplitude (weightedAmp f w) ∧ normAmp (weightedAmp f w) ≤ C * normAmp f := by
    have hX : X 0 f := by simpa only [X, xWeight_zero_eq] using hf
    simpa only [xNorm_zero_eq_normAmp] using
      weighted_amplitude_of_X hX hm (fun k => by simpa only [pow_zero, mul_one] using hb k)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hCutMeas : Measurable (infraredCut c N) := by unfold infraredCut; fun_prop
  have hCutNonneg (k : Space3) : 0 ≤ infraredCut c N k :=
    le_min (mul_nonneg hN (Real.sqrt_nonneg _)) zero_le_one
  have hCutLe (k : Space3) : infraredCut c N k ≤ 1 := min_le_right _ _
  have hCutBound (k : Space3) : |infraredCut c N k| ≤ 1 := by
    rw [abs_of_nonneg (hCutNonneg k)]
    exact hCutLe k
  let cap (k : Space3) := min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hCapMeas : Measurable cap := by dsimp only [cap]; fun_prop
  have hCapBound (k : Space3) : |cap k| ≤ (N : ℝ) := by
    rw [abs_of_nonneg (le_min hN (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact min_le_left _ _
  have hCut : Amplitude u ∧ normAmp u ≤ 1 * normAmp v := hWeight hv hCutMeas hCutBound
  have hFirst : Amplitude (toAmp c u) ∧ normAmp (toAmp c u) ≤ (N : ℝ) * normAmp v := by
    change Amplitude (toAmp c (infraredCutAmp c N v)) ∧
      normAmp (toAmp c (infraredCutAmp c N v)) ≤ _
    rw [toAmp_infraredCutAmp]
    exact hWeight hv hCapMeas hCapBound
  refine ⟨hCut.1, hFirst.1, hCut.2.trans_eq (one_mul _), hFirst.2, ?_⟩
  intro hPhysical
  have hComm : toAmp c u = infraredCutAmp c N (toAmp c v) := by
    funext k
    change toAmp c (infraredCutAmp c N v) k = infraredCutAmp c N (toAmp c v) k
    simp only [toAmp, infraredCutAmp, weightedAmp, smul_smul, mul_comm]
  have hDouble : Amplitude (toAmp c (toAmp c u)) := by
    rw [hComm, toAmp_infraredCutAmp]
    exact (hWeight hPhysical hCapMeas hCapBound).1
  refine ⟨hDouble, ?_, ?_⟩
  · rw [hComm]
    simpa only [infraredCutAmp, one_mul] using (hWeight hPhysical hCutMeas hCutBound).2
  · intro hPositive
    have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hPositive
    let q (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
    let w (k : Space3) := q k * (1 - infraredCut c N k)
    have hqMeas : Measurable q := by dsimp only [q]; fun_prop
    have hwMeas : Measurable w := hqMeas.mul (measurable_const.sub hCutMeas)
    have hwBound (k : Space3) : |w k| ≤ (N : ℝ)⁻¹ := by
      have hq : 0 ≤ q k := Real.sqrt_nonneg _
      rw [abs_of_nonneg (mul_nonneg hq (sub_nonneg.mpr (hCutLe k)))]
      by_cases hk : (N : ℝ) * q k ≤ 1
      · apply (mul_le_of_le_one_right hq (sub_le_self _ (hCutNonneg k))).trans
        rw [← one_div, le_div_iff₀ hNp, mul_comm]
        exact hk
      · change q k * (1 - min ((N : ℝ) * q k) 1) ≤ _
        rw [min_eq_right (lt_of_not_ge hk).le, sub_self, mul_zero]
        exact inv_nonneg.mpr hN
    have he : v - u =ᵐ[volume] weightedAmp (toAmp c v) w := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      have hq : 0 < q k := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
      change v k - infraredCut c N k • v k = (q k * (1 - infraredCut c N k)) • (q k)⁻¹ • v k
      rw [smul_smul, mul_right_comm (q k) (1 - infraredCut c N k), mul_inv_cancel₀ hq.ne',
        one_mul, sub_smul, one_smul]
    have hNorm : normAmp (v - u) = normAmp (weightedAmp (toAmp c v) w) := by
      simp only [normAmp, realFrame_pair_congr he he]
    rw [hNorm]
    exact (hWeight hPhysical hwMeas hwBound).2

end QG.Scalar.Fields
