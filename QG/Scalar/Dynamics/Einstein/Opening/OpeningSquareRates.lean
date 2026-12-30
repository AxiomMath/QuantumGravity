import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcBand

/-! The physical mean after both colours selects the incident band
and leaves room for all square and count cuts. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Geometry (freeEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {L b : ℕ → ℝ} {W : Windows} {ρ : ℝ}
    {f : ℕ → Amp} {u : ℕ → Label} {hp : ∀ n, 0 < L n}

theorem OpeningRotation.square_rates (rot : OpeningRotation (lateShear c) hp b u
    (fun n => toEnergy c (f n))) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n) :
    let d n := L n * normAmp (toEnergy c (f n))^2
    Tendsto d atTop atTop ∧ ∀ᶠ n in atTop,
      let R := (W.stage (L n^5) : ℝ)^(-11/16 : ℝ)/2
      L n^(-1/100:ℝ) ≤ normAmp (toEnergy c (f n))^2 ∧ L n^4 ≤ (d n)^6 ∧
      (d n)^(-1/8:ℝ) ≤ R ∧ R ≤ (W.stage (32*d n/c.mass) : ℝ)^(-11/16 : ℝ)/2 := by
  intro d
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hZero : subpower atTop L (fun _ => 0) 0 := fun ε _ =>
    Eventually.of_forall fun n => by rw [abs_zero]; exact Real.rpow_nonneg (hp n).le _
  have sq := opening_norm_square (fun n => (hu n).2.2) (fun n => (hu n).2.1)
    rot.1 (rot.close z hb hu 0)
  have lower : ∀ᶠ n in atTop, L n^(-1/100:ℝ) ≤ normAmp (toEnergy c (f n))^2 ∧
      L n^(99/100:ℝ) ≤ d n ∧ d n ≤ L n := by
    filter_upwards [opening_floor_prices W hρ hL hZero, sq.2 (1/2) (by norm_num),
      hb.eventually_le_const (by norm_num : (0:ℝ) < 1/2),hL.eventually_ge_atTop 1]
      with n hPrice hSq hb₁ hOne
    have hN := abs_le.mp hSq
    have hLow : L n^(-1/100:ℝ) ≤ normAmp (toEnergy c (f n))^2 :=
      (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (-1/100:ℝ) ≤ -1/10000)).trans
        ((hPrice (hr n)).2.1.trans (by nlinarith only [hN.1,sq_nonneg (b n)]))
    refine ⟨hLow,?_,mul_le_of_le_one_right (hp n).le (by nlinarith only [hN.2,hb₁,(hu n).2.2])⟩
    exact (show L n^(99/100:ℝ) = L n * L n^(-1/100:ℝ) by
      rw [mul_comm,← Real.rpow_add_one (hp n).ne']; norm_num).trans_le
        (mul_le_mul_of_nonneg_left hLow (hp n).le)
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono' _ (lower.mono fun _ h => h.2.1)
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hL)
  have hTop := (hd.const_mul_atTop (by norm_num : (0:ℝ) < 32)).atTop_div_const hMass
  refine ⟨hd,?_⟩
  filter_upwards [lower, opening_radius_slow W zero_lt_one hL (1/32) (by norm_num),
    (W.unbounded.comp hTop).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).comp hL).eventually_ge_atTop 2,
    hL.eventually_ge_atTop (32/c.mass),hL.eventually_ge_atTop 1]
    with n hBounds hSlow hW hTwo hConst hOne R
  let t : ℝ := W.stage (L n^5)
  have hPos := hp n
  have hd₀ := (Real.rpow_pos_of_pos hPos _).trans_le hBounds.2.1
  have hArg : 32*d n/c.mass ≤ L n^5 := calc
    _ = 32/c.mass * d n := by ring
    _ ≤ L n * L n := mul_le_mul hConst hBounds.2.2 hd₀.le hPos.le
    _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_right₀ hOne (by decide)
  have hStage : (1:ℝ) ≤ W.stage (32*d n/c.mass) := by exact_mod_cast hW
  have hInc := (Nat.cast_le (α := ℝ)).mpr (W.increasing hArg)
  have ht : 1 ≤ t := hStage.trans hInc
  have hBound : t ≤ L n^(1/16:ℝ) := by
    have hRad := opening_radius_pos W zero_lt_one (L n)
    rw [abs_of_pos (inv_pos.mpr hRad),zero_add] at hSlow
    calc
      t ≤ 1+t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 (L n))⁻¹)^2 := by
        change 1+t = ((1/Real.sqrt (1+t))⁻¹)^2
        rw [one_div,inv_inv,Real.sq_sqrt (by positivity)]
      _ ≤ (L n^(1/32:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRad.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hPos.le]; norm_num
  refine ⟨hBounds.1,?_,?_,div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hStage) hInc (by norm_num)) (by norm_num)⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hPos.le _) hBounds.2.1 6)
    rw [← Real.rpow_mul_natCast hPos.le,← Real.rpow_natCast (L n) 4]
    exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  · have hCost : 2 * t^(11/16:ℝ) ≤ (d n)^(1/8:ℝ) := calc
      _ ≤ L n^(1/32:ℝ) * L n^(1/16:ℝ) :=
        mul_le_mul hTwo ((Real.rpow_le_self_of_one_le ht (by norm_num)).trans hBound)
          (Real.rpow_nonneg (zero_le_one.trans ht) _) (Real.rpow_nonneg hPos.le _)
      _ ≤ (L n^(99/100:ℝ))^(1/8:ℝ) := by
        rw [← Real.rpow_add hPos,← Real.rpow_mul hPos.le]
        exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hPos.le _) hBounds.2.1 (by norm_num)
    change (d n)^(-1/8:ℝ) ≤ t^(-11/16:ℝ)/2
    rw [neg_div,neg_div,Real.rpow_neg hd₀.le,Real.rpow_neg (zero_le_one.trans ht),
      div_eq_mul_inv _ (2:ℝ),← mul_inv_rev]
    exact inv_anti₀ (mul_pos zero_lt_two (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)) hCost

end QG.Scalar.Dynamics.Einstein
