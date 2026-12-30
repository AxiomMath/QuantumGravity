import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! Frequency gaps and price separation for the retained TT strips. -/

noncomputable section

open Filter Set
open private ttWindow from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

local notation "price" => fun R : ℝ => R / Real.sqrt (Real.log R)

private theorem ttPrice_ratio {a b : ℝ} (ha : 1 ≤ Real.log a) (ha₀ : 0 < a) (hab : a ≤ b) :
    b * price a ^ 2 ≤ a * price b ^ 2 := by
  have hb₀ := ha₀.trans_le hab
  have hLa : 0 < Real.log a := zero_lt_one.trans_le ha
  have hLb := hLa.trans_le (Real.log_le_log ha₀ hab)
  have hba : 1 ≤ b/a := (le_div_iff₀ ha₀).2 (by simpa using hab)
  have h := Real.log_le_sub_one_of_pos (div_pos hb₀ ha₀)
  rw [Real.log_div hb₀.ne' ha₀.ne'] at h
  have hLog : Real.log b ≤ (b/a) * Real.log a := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ha)]
  have hEq : a * ((b/a) * Real.log a) = b * Real.log a := by field_simp
  have hLog' : a * Real.log b ≤ b * Real.log a :=
    (mul_le_mul_of_nonneg_left hLog ha₀.le).trans_eq hEq
  dsimp only
  rw [div_pow, div_pow, Real.sq_sqrt hLa.le, Real.sq_sqrt hLb.le, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ hLa hLb).2
  calc
    (b * a^2) * Real.log b = (a*b) * (a * Real.log b) := by ring
    _ ≤ (a*b) * (b * Real.log a) := mul_le_mul_of_nonneg_left hLog' (mul_nonneg ha₀.le hb₀.le)
    _ = (a * b^2) * Real.log a := by ring

/-- A common maximum in two retained strips bounds the two original
carrying prices by a constant ratio, independent of the enlarged dyad. -/
theorem impulse_ttWindow_comparable {C a b e : ℝ} (hC : 1 ≤ C)
    (ha : Real.exp 1 ≤ a) (hb : Real.exp 1 ≤ b)
    (hea : e ∈ ttWindow C a) (heb : e ∈ ttWindow C b) :
    a ≤ C^4 * b ∧ b ≤ C^4 * a := by
  have ordered {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v)
      (heu : e ∈ ttWindow C u) (hev : e ∈ ttWindow C v) : v ≤ C^4 * u := by
    have hu₀ := (Real.exp_pos 1).trans_le hu
    have hv₀ := hu₀.trans_le huv
    have hLog : 1 ≤ Real.log u := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
    have hPu : 0 < price u := div_pos hu₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hLog))
    have hPv : 0 ≤ price v := by positivity
    have hC₀ := zero_lt_one.trans_le hC
    have hStrip : price v / C ≤ C * price u := hev.1.trans heu.2
    have hPrice : price v ≤ C^2 * price u := by
      calc
        _ ≤ (C * price u) * C := (div_le_iff₀ hC₀).mp hStrip
        _ = _ := by ring
    have hSquared := pow_le_pow_left₀ hPv hPrice 2
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hPu)
    calc
      v * price u ^ 2 ≤ u * price v ^ 2 := ttPrice_ratio hLog hu₀ huv
      _ ≤ u * (C^2 * price u)^2 := mul_le_mul_of_nonneg_left hSquared hu₀.le
      _ = (C^4 * u) * price u ^ 2 := by ring
  have hC₄ : 1 ≤ C ^ 4 := one_le_pow₀ hC
  rcases le_total a b with hab | hba
  · exact ⟨hab.trans (le_mul_of_one_le_left ((Real.exp_pos 1).trans_le hb).le hC₄),
      ordered ha hab hea heb⟩
  · exact ⟨ordered hb hba heb hea,
      hba.trans (le_mul_of_one_le_left ((Real.exp_pos 1).trans_le ha).le hC₄)⟩

/-- At sufficiently large ordinary carrying dyads the lower edge of the
carried strip lies above the old TT cutoff, even for the widened old dyads. -/
theorem impulse_ttWindow_old_gap {C A : ℝ} (hC : 1 ≤ C) (hA : 0 < A) :
    ∀ᶠ u : ℝ in atTop, ∀ {d R : ℝ}, 0 ≤ d → d ≤ A * u^(3/2 : ℝ) →
      1 < R → u^(3/5 : ℝ) ≤ C * R →
      d^(3/20 : ℝ) < price R / C := by
  have hC₀ := zero_lt_one.trans_le hC
  have hCost := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/40)).eventually
    (eventually_gt_atTop ((A^(3/20 : ℝ)) * (C * Real.sqrt C)))
  filter_upwards [eventually_gt_atTop (0:ℝ), hCost] with u hu hBig d R hd hdu hR hPrice
  have hR₀ := zero_lt_one.trans hR
  have hLog := Real.log_pos hR
  have hLower : Real.sqrt R ≤ price R := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hLog)).2
    calc
      Real.sqrt R * Real.sqrt (Real.log R) ≤ Real.sqrt R * Real.sqrt R :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hR₀]))
          (Real.sqrt_nonneg R)
      _ = R := Real.mul_self_sqrt hR₀.le
  have hSqrt : u^(3/10 : ℝ) ≤ Real.sqrt C * Real.sqrt R := by
    have h := Real.sqrt_le_sqrt hPrice
    rwa [Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le,
      show (3 / 5 : ℝ) * (1 / 2) = 3 / 10 by norm_num] at h
  have hOld : d^(3/20 : ℝ) ≤ A^(3/20 : ℝ) * u^(9/40 : ℝ) := by
    calc
      _ ≤ (A * u^(3/2 : ℝ))^(3/20 : ℝ) := Real.rpow_le_rpow hd hdu (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hA.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
        norm_num
  have hMargin := mul_lt_mul_of_pos_right hBig (Real.rpow_pos_of_pos hu (9/40 : ℝ))
  rw [← Real.rpow_add hu, show (3/40 : ℝ) + 9/40 = 3/10 by norm_num] at hMargin
  apply (lt_div_iff₀ hC₀).2
  apply lt_of_mul_lt_mul_right (a := Real.sqrt C) _ (Real.sqrt_nonneg C)
  calc
    d^(3/20 : ℝ) * C * Real.sqrt C ≤ (A^(3/20 : ℝ) * (C * Real.sqrt C)) * u^(9/40 : ℝ) := by
      calc
        _ ≤ (A^(3/20 : ℝ) * u^(9/40 : ℝ)) * C * Real.sqrt C :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOld hC₀.le) (Real.sqrt_nonneg C)
        _ = _ := by ring
    _ < u^(3/10 : ℝ) := hMargin
    _ ≤ Real.sqrt C * Real.sqrt R := hSqrt
    _ ≤ price R * Real.sqrt C := by
      rw [mul_comm (Real.sqrt C)]
      exact mul_le_mul_of_nonneg_right hLower (Real.sqrt_nonneg C)

end QG.Scalar.Dynamics.Radiation
