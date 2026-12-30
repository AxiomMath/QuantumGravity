import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

/-! The charge on the actual kinetic window at the rounded moving-cell scale. -/

noncomputable section

namespace QG.Scalar.Binding.PrivateMovingPrice

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open private kappa_pos from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private mid_pos scale_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private sharp_midpoint from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry

variable {b : Radius} (p : Body.Calibration b)

private theorem abs_rpow_sub_one (t : ℝ) (ht : 0 ≤ t) :
    |t ^ (3/8 : ℝ) - 1| ≤ |t - 1| := by
  by_cases h : t ≤ 1
  · have hpow : t ^ (3/8 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow ht h (by norm_num : (0 : ℝ) ≤ 3/8)
    rw [abs_of_nonpos (sub_nonpos.mpr hpow), abs_of_nonpos (sub_nonpos.mpr h)]
    exact neg_le_neg (sub_le_sub_right (Real.self_le_rpow_of_le_one ht h (by norm_num)) 1)
  · have h' : 1 ≤ t := le_of_not_ge h
    have hpow : 1 ≤ t ^ (3/8 : ℝ) := Real.one_le_rpow h' (by norm_num)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr h')]
    exact sub_le_sub_right (Real.rpow_le_self_of_one_le h' (by norm_num)) 1

/-- On the nonnegative kinetic half-line, comparison to the exact centre needs only
its midpoint-to-target ratio. -/
theorem charge_error (a : Cell) {D : ℝ} (hindex : 0 < a.scaleIndex) (hD : 0 ≤ D) :
    |Body.charge p true (a.scale * D) - a.mid| ≤
      (a.mid / MovingFilling.target p a) * |D - MovingFilling.target p a| := by
  let T := MovingFilling.target p a
  have hs := scale_pos a hindex
  have hm := mid_pos a
  have hκ := kappa_pos p true
  have hT : 0 < T := div_pos (Real.rpow_pos_of_pos (div_pos hm hκ) _) hs
  have hcentre : Body.charge p true (a.scale * T) = a.mid := by
    rw [show a.scale * T = (a.mid / Body.kappa p true) ^ (8 / 3 : ℝ) by
      dsimp only [T, MovingFilling.target]
      exact mul_div_cancel₀ _ hs.ne']
    unfold Body.charge
    rw [← Real.rpow_mul (div_nonneg hm.le hκ.le),
      show (8/3 : ℝ) * (3/8) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hκ.ne']
  have hfactor : Body.charge p true (a.scale * D) = a.mid * (D / T) ^ (3/8 : ℝ) := by
    rw [show a.scale * D = (a.scale * T) * (D / T) by field_simp [hT.ne']]
    rw [Body.charge, Real.mul_rpow (mul_nonneg hs.le hT.le) (div_nonneg hD hT.le),
      ← mul_assoc, ← Body.charge, hcentre]
  rw [show Body.charge p true (a.scale * D) - a.mid =
    a.mid * ((D / T) ^ (3/8 : ℝ) - 1) by rw [hfactor, mul_sub, mul_one],
    abs_mul, abs_of_pos hm]
  calc
    _ ≤ a.mid * |D / T - 1| :=
      mul_le_mul_of_nonneg_left (abs_rpow_sub_one (D / T) (div_nonneg hD hT.le)) hm.le
    _ = _ := by
      rw [show D / T - 1 = (D - T) / T by rw [sub_div, div_self hT.ne'], abs_div, abs_of_pos hT]
      ring

private theorem target_lower (a : Cell) (ha : 10 ≤ a.scaleIndex) :
    (((9/10 : ℝ)^4 / Body.kappa p true) ^ (8/3 : ℝ)) * a.scale ^ (5/3 : ℝ) ≤
      MovingFilling.target p a := by
  let q := (9/10 : ℝ)^4 / Body.kappa p true
  have hκ := kappa_pos p true
  have hq : 0 ≤ q := div_nonneg (by norm_num) hκ.le
  have hs := scale_pos a (by omega)
  have hlo : q * a.scale ≤ a.mid / Body.kappa p true := by
    rw [show q * a.scale = ((9/10 : ℝ)^4 * a.scale) / Body.kappa p true by dsimp only [q]; ring]
    exact div_le_div_of_nonneg_right (sharp_midpoint ha).1 hκ.le
  have hh := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (mul_nonneg hq hs.le) hlo (by norm_num : (0 : ℝ) ≤ 8/3)) hs.le
  have hr : a.scale ^ (8/3 : ℝ) / a.scale = a.scale ^ (5/3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one a.scale]
    rw [← Real.rpow_sub hs]
    norm_num
  rw [Real.mul_rpow hq hs.le, mul_div_assoc, hr] at hh
  exact hh

/-- One scale floor suffices for the uniform hard-price error and the common nonnegative band. -/
theorem uniform_price {τ : ℝ} (hτ : τ ≤ 1/2048) :
    ∃ C > (0 : ℝ), ∃ first : ℕ, ∀ a : Cell, first ≤ a.scaleIndex → ∀ D : ℝ,
      0 ≤ D → |D - MovingFilling.target p a| ≤ a.scale ^ (-1 + 2*τ : ℝ) →
      |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5/3 + 2*τ : ℝ) ∧
      Body.charge p true (a.scale * D) ∈ Set.Icc 0 (4*a.scale) := by
  let A := ((9/10 : ℝ)^4 / Body.kappa p true) ^ (8/3 : ℝ)
  let C := 2 / A
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos (by norm_num) (kappa_pos p true)) _
  have hC : 0 < C := div_pos (by norm_num) hA
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨C, hC, max 10 N, fun a ha D hD hwindow => ?_⟩
  have ha₁ : 10 ≤ a.scaleIndex := (le_max_left _ _).trans ha
  have hm : 0 < a.scaleIndex := by omega
  have hs := scale_pos a hm
  have hi : (1 : ℝ) ≤ a.scaleIndex := by exact_mod_cast (show 1 ≤ a.scaleIndex by omega)
  have hidx : (a.scaleIndex : ℝ) ≤ a.scale := by
    change (a.scaleIndex : ℝ) ≤ (a.scaleIndex : ℝ)^4
    simpa only [pow_one] using pow_le_pow_right₀ hi (by decide : 1 ≤ (4 : ℕ))
  have hone : 1 ≤ a.scale := hi.trans hidx
  have hNi : (N : ℝ) ≤ a.scaleIndex := by
    exact_mod_cast (le_max_right 10 N).trans ha
  have hCs : C ≤ a.scale := hN.trans (hNi.trans hidx)
  have hmid : a.mid ≤ 2 * a.scale := (sharp_midpoint ha₁).2.trans (by gcongr; norm_num)
  have hT : 0 < A * a.scale ^ (5/3 : ℝ) := mul_pos hA (Real.rpow_pos_of_pos hs _)
  have hratio : a.mid / MovingFilling.target p a ≤ C * a.scale ^ (-2/3 : ℝ) := by
    calc
      _ ≤ a.mid / (A * a.scale ^ (5/3 : ℝ)) :=
        div_le_div_of_nonneg_left (mid_pos a).le hT (target_lower p a ha₁)
      _ ≤ (2 * a.scale) / (A * a.scale ^ (5/3 : ℝ)) := div_le_div_of_nonneg_right hmid hT.le
      _ = C * (a.scale / a.scale ^ (5/3 : ℝ)) := by dsimp only [C]; ring
      _ = _ := by
        congr 1
        calc
          _ = a.scale ^ (1 : ℝ) / a.scale ^ (5/3 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hs]; norm_num
  have herr : |Body.charge p true (a.scale * D) - a.mid| ≤ C * a.scale ^ (-5/3 + 2*τ : ℝ) := by
    calc
      _ ≤ _ := charge_error p a hm hD
      _ ≤ (C * a.scale ^ (-2/3 : ℝ)) * a.scale ^ (-1 + 2*τ : ℝ) :=
        mul_le_mul hratio hwindow (abs_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hs.le _))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hs]
        congr 2
        ring
  have honeErr : C * a.scale ^ (-5/3 + 2*τ : ℝ) ≤ 1 := by
    calc
      _ ≤ C * a.scale ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hone (by linarith)) hC.le
      _ = C / a.scale := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hs).mpr hCs
  refine ⟨herr, ?_, ?_⟩
  · exact mul_nonneg (kappa_pos p true).le (Real.rpow_nonneg (mul_nonneg hs.le hD) _)
  · linarith [(abs_le.mp (herr.trans honeErr)).2]


end QG.Scalar.Binding.PrivateMovingPrice
