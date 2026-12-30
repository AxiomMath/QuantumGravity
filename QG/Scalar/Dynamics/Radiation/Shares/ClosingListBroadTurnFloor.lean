import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveClock
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor

/-! Clock floors for turns above the square-channel threshold. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false

/-- A first-norm lower bound at the opening stage yields both turn floors. -/
theorem broad_turn_floor {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hW : TrialOnsets W) (hx : BroadEntry c L b x)
    {K : ℝ} (hK : 0 < K)
    (hLarge : ∀ᶠ n in atTop,
      K*(W.stage (L n^5):ℝ)^(-(23/32):ℝ) ≤ xNorm 1 (toEnergy c (x n))^2) :
    ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-(3/2):ℝ) < E ∧ L n^(99/100:ℝ) ≤ L n*E := by
  let y (n : ℕ) := toEnergy c (x n)
  let E (n : ℕ) := xNorm 0 (y n)^2
  let A (n : ℕ) : ℝ := W.stage (L n^5)
  let S (n : ℕ) := broadShareStage W (L n)
  have hATop : Tendsto A atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp
      ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hs.1))
  have hSTop : Tendsto S atTop atTop := (broad_share_stage_top W).comp hs.1
  have hy := (hx.labels hs.1 (hs.2.mono_right nhdsWithin_le_nhds) W).1
  obtain ⟨M, hM, hBound⟩ := hy.bounded
  let D := M 2 + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (hM 2) zero_lt_one
  let k := (K/D)^2
  have hk : 0 < k := pow_pos (div_pos hK hD) _
  have hLower : ∀ᶠ n in atTop, k * (A n)^(-(23/16):ℝ) ≤ E n := by
    filter_upwards [hLarge, hy.smooth, hBound, hATop.eventually_ge_atTop 1]
      with n hLarge hSmooth hBound hA
    have hA₀ : 0 ≤ A n := zero_le_one.trans hA
    have hInterp := broad_xNorm_one_sq_le hSmooth.1
    rw [← xNorm_zero_eq_normAmp] at hInterp
    have hND : K*(A n)^(-(23/32):ℝ) ≤ xNorm 0 (y n)*D :=
      hLarge.trans (hInterp.trans (mul_le_mul_of_nonneg_left
        ((hBound 2).trans (le_add_of_nonneg_right zero_le_one)) (xNorm_nonneg _ _)))
    have hX : (K/D)*(A n)^(-(23/32):ℝ) ≤ xNorm 0 (y n) := by
      rw [mul_comm (K/D), ← mul_div_assoc, mul_comm ((A n)^(-(23/32):ℝ))]
      exact (div_le_iff₀ hD).2 hND
    calc
      k * (A n)^(-(23/16):ℝ) = ((K/D)*(A n)^(-(23/32):ℝ))^2 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hA₀]
        norm_num [k]
      _ ≤ E n := pow_le_pow_left₀
        (mul_nonneg (div_nonneg hK.le hD.le) (Real.rpow_nonneg hA₀ _)) hX 2
  have hScaled : ∀ᶠ n in atTop, k ≤ E n * (1+(W.stage (L n^5):ℝ))^2 := by
    filter_upwards [hLower, hATop.eventually_ge_atTop 1] with n hn hA
    have hA₀ : 0 < A n := zero_lt_one.trans_le hA
    have hInv : (A n)^(-2:ℝ) ≤ (A n)^(-(23/16):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    have hDiv : k / (A n)^2 ≤ E n := by
      simpa only [Real.rpow_neg hA₀.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left hInv hk.le).trans hn
    exact ((div_le_iff₀ (pow_pos hA₀ 2)).1 hDiv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA₀.le
        (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _))
  have hClock := broad_clock_floor hW hs.1 hk hScaled
  let k' := k * (2:ℝ)^(-(23/16):ℝ)
  have hk' : 0 < k' := mul_pos hk (Real.rpow_pos_of_pos (by norm_num) _)
  have hGap : Tendsto (fun n => (S n)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp hSTop
  filter_upwards [hClock, hLower, hs.1.eventually (broad_clock_stage hW),
    hATop.eventually_ge_atTop 1, hSTop.eventually_ge_atTop 1,
    hGap.eventually_gt_atTop (k'⁻¹)] with n hClock hn hStage hA hS hGap
  have hA₀ : 0 < A n := zero_lt_one.trans_le hA
  have hS₀ : 0 < S n := zero_lt_one.trans_le hS
  have hAS : A n ≤ 2*S n := (le_add_of_nonneg_left zero_le_one).trans hStage
  have hStageLower : k' * (S n)^(-(23/16):ℝ) ≤ E n := calc
    _ = k * (2*S n)^(-(23/16):ℝ) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hS₀.le]
      exact mul_assoc _ _ _
    _ ≤ k * (A n)^(-(23/16):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hA₀ hAS (by norm_num)) hk.le
    _ ≤ E n := hn
  have hBig : 1 < k'*(S n)^(1/16:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hk').1 (by simpa only [one_div] using hGap)
  change (S n)^(-(3/2):ℝ) < E n ∧ L n^(99/100:ℝ) ≤ L n*E n
  refine ⟨lt_of_lt_of_le ?_ hStageLower, hClock.2⟩
  calc
    (S n)^(-(3/2):ℝ) = 1 * (S n)^(-(3/2):ℝ) := (one_mul _).symm
    _ < (k'*(S n)^(1/16:ℝ)) * (S n)^(-(3/2):ℝ) :=
      mul_lt_mul_of_pos_right hBig (Real.rpow_pos_of_pos hS₀ _)
    _ = k' * (S n)^(-(23/16):ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hS₀]
      norm_num

/-- A nonzero leading label gives the turn floors above the signed
strength threshold. -/
theorem BroadShareExpansion.turn_lower {c : Constants} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (hx : BroadShareExpansion c W δ a L b x u v) (hs : SmallSignal L b)
    (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a) (hu : u ≠ 0)
    (hLarge : ∀ᶠ n in atTop, 2*(W.stage (L n^5):ℝ)^(-(23/32):ℝ) < (b n)^2) :
    ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-(3/2):ℝ) < E ∧ L n^(99/100:ℝ) ≤ L n*E := by
  obtain ⟨M, hM, hLower⟩ := hx.lower hδ ha hs hu
  apply broad_turn_floor hs hW hx.entry (K := 2*M^2) (by positivity)
  filter_upwards [hLarge, hLower] with n hLarge hLower
  have hSq := pow_le_pow_left₀ (mul_nonneg hM.le (abs_nonneg (b n))) hLower.2 2
  rw [mul_pow, sq_abs] at hSq
  calc
    _ = M^2 * (2*(W.stage (L n^5):ℝ)^(-(23/32):ℝ)) := by ring
    _ ≤ M^2 * (b n)^2 := mul_le_mul_of_nonneg_left hLarge.le (sq_nonneg _)
    _ ≤ _ := hSq

/-- The laboratory clock diverges along any sequence with the turn floors. -/
theorem broad_turn_floored {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop)
    (h : ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-(3/2):ℝ) < E ∧ L n^(99/100:ℝ) ≤ L n*E) :
    Tendsto (fun n => L n * xNorm 0 (toEnergy c (x n))^2) atTop atTop :=
  tendsto_atTop_mono' atTop (h.mono fun _ hn => hn.2)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL)

end QG.Scalar.Dynamics.Radiation
