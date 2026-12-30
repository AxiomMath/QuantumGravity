import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput

/-! Weighted bounds and linearity for laboratory amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private ampLp_real_smul from QG.Scalar.Fields.Operators.Infrared

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Every fixed weighted norm of the laboratory amplitude satisfies the
eventual quadratic bound in the rounded scale. -/
theorem broad_lab_bound {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hx : MiddleInput b x) (m : ℕ) :
    ∀ᶠ n in atTop, let y := dilate (L n) (L n • x n)
      Amplitude y ∧ (∀ k, Amplitude (weightAmp (labelWeight k) y)) ∧
        normAmp (weightAmp (labelWeight m) y) ≤ (⌈L n⌉₊ : ℝ)^2 := by
  obtain ⟨D, _, hSize⟩ := hx.size m
  have hb : Tendsto b atTop (𝓝 0) := hs.2.mono_right nhdsWithin_le_nhds
  have hSmall : Tendsto (fun n => D * b n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := D)).mul hb
  filter_upwards [hs.1.eventually_ge_atTop 1, hSize, hSmall.eventually_lt_const zero_lt_one]
    with n hn hSize hSmall
  let l := L n
  have hl : 0 < l := zero_lt_one.trans_le hn
  have hScaled := line_valid (hx.valid n) l
  have hWeighted (k : ℕ) : Amplitude (weightAmp (labelWeight k) (l • x n)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hx.weighted n k) l
  choose B hB hMap using fun k : ℕ => broad_weight_dilate hn k
  have hy (k : ℕ) := hMap k hScaled (hWeighted k)
  refine ⟨dilate_valid hl hScaled, fun k => (hy k).1, ?_⟩
  change normAmp (weightAmp (labelWeight m) (dilate l (l • x n))) ≤ (⌈l⌉₊ : ℝ)^2
  have hInput : normAmp (weightAmp (labelWeight m) (x n)) ≤ 1 := hSize.trans hSmall.le
  have hPow : l ^ (3/4 : ℝ) ≤ l := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (show (3/4 : ℝ) ≤ 1 by norm_num)
  rw [← ampLp_norm (hy m).1, ← (hy m).2]
  calc
    _ ≤ l ^ (3/4 : ℝ) * ‖ampLp (weightAmp (labelWeight m) (l • x n))‖ :=
      (B m).le_of_opNorm_le (hB m) _
    _ = l ^ (3/4 : ℝ) * (l * normAmp (weightAmp (labelWeight m) (x n))) := by
      rw [ampLp_norm (hWeighted m), weightAmp_real_smul,
        normAmp_real_smul _ (hx.weighted n m), abs_of_pos hl]
    _ ≤ l * l := by
      have hInner : l * normAmp (weightAmp (labelWeight m) (x n)) ≤ l := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hInput hl.le
      exact mul_le_mul hPow hInner (mul_nonneg hl.le (Real.sqrt_nonneg _)) hl.le
    _ ≤ (⌈l⌉₊ : ℝ)^2 := by
      rw [← pow_two]
      exact pow_le_pow_left₀ hl.le (Nat.le_ceil _) 2

/-- The order-two weighted laboratory readout preserves real linear combinations
of admissible amplitudes. -/
theorem broad_lab_sum {l : ℝ} (hl : 1 ≤ l) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hfw : Amplitude (weightAmp (labelWeight 2) f))
    (hgw : Amplitude (weightAmp (labelWeight 2) g)) (s : ℝ) :
    let W := fun z : Amp => ampLp (weightAmp (labelWeight 2) (dilate l (l • z)))
    W (f + s • g) = W f + s • W g := by
  intro W
  let P := weightAmp (labelWeight 2)
  obtain ⟨B, _, hMap⟩ := broad_weight_dilate hl 2
  have hRead {z : Amp} (hz : Amplitude z) (hzW : Amplitude (P z)) :
      W z = B (l • ampLp (P z)) := by
    have hScaled : Amplitude (weightAmp (labelWeight 2) (l • z)) := by
      rw [weightAmp_real_smul]
      exact line_valid hzW l
    have h := (hMap (line_valid hz l) hScaled).2.symm
    rwa [weightAmp_real_smul, ampLp_real_smul _ hzW] at h
  have hAdd : P (f + s • g) = P f + s • P g := by
    change weightAmp (labelWeight 2) (f + s • g) = _
    calc
      _ = P f + P (s • g) := funext fun k => smul_add _ _ _
      _ = _ := congrArg (P f + ·) (weightAmp_real_smul _ _ _)
  have hSumW : Amplitude (P (f + s • g)) := by
    rw [hAdd]
    exact amplitude_add hfw (line_valid hgw s)
  rw [hRead (amplitude_add hf (line_valid hg s)) hSumW, hRead hf hfw, hRead hg hgw,
    hAdd, ampLp_add hfw (line_valid hgw s), ampLp_real_smul _ hgw]
  simp only [smul_add, map_add, map_smul]
  rw [smul_comm l s]

end QG.Scalar.Dynamics.Radiation
