import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryKick
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.Shares.BroadReach
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadLabImpulse

/-! `sp:II:dy:hits`. Laboratory readouts at bounded strength, including the round trip
between amplitude and energy coordinates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}

/-- The order-six budget here is used only inside the compact drift
image at each fixed ceiling. It costs no power in the measured norm. -/
theorem orbit_lab_moment (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) :
    ∀ᶠ n in atTop, let u := dilate (L n) (L n • x n)
      Amplitude u ∧ (∀ k, Amplitude (weightAmp (labelWeight k) u)) ∧
        normAmp (weightAmp (labelWeight 6) u) ≤ (⌈L n⌉₊ : ℝ)^3 := by
  obtain ⟨B,_,hB⟩ := (orbit_bounded_input hx).size 6
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually_ge_atTop B,hB] with n hl hB hSize
  let l := L n
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hScaled := line_valid (hx.input.valid n) l
  have hWeight (k : ℕ) : Amplitude (weightAmp (labelWeight k) (l • x n)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hx.input.weighted n k) l
  choose D hD hMap using fun k : ℕ => broad_weight_dilate hl k
  have hy (k : ℕ) := hMap k hScaled (hWeight k)
  refine ⟨dilate_valid hl₀ hScaled,fun k => (hy k).1,?_⟩
  rw [mul_one] at hSize
  have hPow : l^(3/4:ℝ) ≤ l := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (3/4:ℝ) ≤ 1)
  rw [← ampLp_norm (hy 6).1,← (hy 6).2]
  refine ((D 6).le_of_opNorm_le (hD 6) _).trans ?_
  rw [ampLp_norm (hWeight 6),weightAmp_real_smul,normAmp_real_smul _ (hx.input.weighted n 6),
    abs_of_pos hl₀]
  calc
    _ ≤ l * (l * l) := mul_le_mul hPow (mul_le_mul_of_nonneg_left (hSize.trans hB) hl₀.le)
        (mul_nonneg hl₀.le (Real.sqrt_nonneg _)) hl₀.le
    _ = l^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ hl₀.le (Nat.le_ceil _) 3

theorem orbit_lab_round (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) :
    ∀ᶠ n in atTop, broadLabRead (L n) (toAmp c (toEnergy c (x n))) = broadLabRead (L n) (x n) := by
  filter_upwards [hL.eventually_gt_atTop 0,orbit_lab_moment hL hx,
    orbit_lab_moment hL (orbit_entry_energy hx)] with n hl h h'
  apply ampLp_congr (h'.2.1 2) (h.2.1 2)
  filter_upwards [dilate_congr_amp hl ((toAmp_toEnergy c (x n)).const_smul (L n))] with k hk
  exact congrArg (fun u => (labelWeight 2 k : ℂ) • u) hk

end QG.Scalar.Dynamics.Einstein
