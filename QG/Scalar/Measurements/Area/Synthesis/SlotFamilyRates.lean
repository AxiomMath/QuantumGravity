import QG.Scalar.Measurements.Area.LowBlock.Bands

/-! Uniform scalar budgets for the physical infrared slot fit. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Area.Synthesis

open QG.Scalar.Measurements.Area.LowBlock

theorem slot_family_poly_exp (C : ℝ) (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, C*a^n ≤ Real.exp a := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop n).eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with a ha h₁
  exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le h₁) _)).mp ha

private theorem slot_family_log_lower {a : ℝ} (ha : 16 ≤ a) : 1 ≤ Real.log a := by
  have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith only [ha]))
  simpa only [Real.log_exp] using h

private theorem slot_family_ceil_eight {a : ℝ} (ha : 16 ≤ a) :
    (⌈a^8⌉₊ : ℝ) ≤ a^8+1 :=
  (Nat.ceil_lt_add_one (pow_nonneg (by linarith only [ha]) 8)).le

theorem slot_family_difference_scales {a R B : ℝ} (ha : 16 ≤ a) (hR : a^100 ≤ R) (hB : B ≤ a) :
    B*a^3+B*a ≤ (⌈a^8⌉₊ : ℝ)*Real.log a ∧
      8*((⌈a^8⌉₊ : ℝ)+2) ≤ Real.sqrt R ∧
      2*(⌈a^8⌉₊ : ℝ)*Real.log a ≤ R := by
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have ha₀ : 0 ≤ a := zero_le_one.trans ha₁
  have hLog := slot_family_log_lower ha
  have hLog' : Real.log a ≤ a := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ha₁)
    linarith only [h]
  have hMono {m n : ℕ} (h : m ≤ n) : a^m ≤ a^n := pow_le_pow_right₀ ha₁ h
  have hSquare : a^2 ≤ a^4 := hMono (by decide)
  have hA8 : 1 ≤ a^8 := one_le_pow₀ ha₁
  have hM : a^8 ≤ (⌈a^8⌉₊ : ℝ) := Nat.le_ceil _
  have hM' := slot_family_ceil_eight ha
  have h16 : 2*a^4 ≤ a^8 := by
    calc
      _ ≤ a^4*a^4 := mul_le_mul_of_nonneg_right
        ((by linarith only [ha] : 2 ≤ a).trans (le_self_pow₀ ha₁ (by decide))) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ a*a^3+a*a := add_le_add (mul_le_mul_of_nonneg_right hB (by positivity))
        (mul_le_mul_of_nonneg_right hB ha₀)
      _ ≤ 2*a^4 := by nlinarith only [hSquare]
      _ ≤ a^8 := h16
      _ ≤ _ := hM.trans (le_mul_of_one_le_right (by positivity) hLog)
  · have hSqrt : a^50 ≤ Real.sqrt R := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt ((pow_nonneg ha₀ 100).trans hR), show (a^50)^2 = a^100 by ring]
      exact hR
    calc
      _ ≤ 32*a^8 := by linarith only [hM', hA8]
      _ ≤ a^10 := by
        have hSquare : (32 : ℝ) ≤ a^2 := (by norm_num : (32 : ℝ) ≤ 16^2).trans
          (pow_le_pow_left₀ (by norm_num) ha 2)
        have hh := mul_le_mul_of_nonneg_right hSquare (pow_nonneg ha₀ 8)
        nlinarith only [hh]
      _ ≤ a^50 := hMono (by decide)
      _ ≤ _ := hSqrt
  · calc
      _ ≤ 2*(2*a^8)*a := by gcongr; linarith only [hM', hA8]
      _ = 4*a^9 := by ring
      _ ≤ a^10 := by
        have hh := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ a by linarith only [ha])
          (pow_nonneg ha₀ 9)
        nlinarith only [hh]
      _ ≤ a^100 := hMono (by decide)
      _ ≤ _ := hR

theorem slot_family_small_radius (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ a : ℝ in atTop, ∀ R ≥ a^100, ∀ L ≥ (1 : ℝ), 1+Real.log L ≤ a →
      lowRadius R ≤ L ∧
      C * lowRadius R * Real.sqrt ((1+Real.log (L/lowRadius R))^5) ≤ Real.exp (-17*R/20) := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (slot_family_poly_exp (C*30^3) 3)
  filter_upwards [eventually_ge_atTop (max (1600 : ℝ) (10*r₀))] with a ha R hR L hL hLa
  have ha₁ : 1 ≤ a := by linarith only [le_max_left (1600 : ℝ) (10*r₀), ha]
  have hAR : a ≤ R := (le_self_pow₀ ha₁ (by decide : (100 : ℕ) ≠ 0)).trans hR
  have hRbig : 1600 ≤ R := (le_max_left _ _).trans (ha.trans hAR)
  have hR₀ : 0 ≤ R := by linarith only [hRbig]
  have hSqrt : 2*Real.sqrt R ≤ R/20 := by
    have hs : 40 ≤ Real.sqrt R := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt hR₀]; norm_num; exact hRbig)
    nlinarith only [Real.sq_sqrt hR₀, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg R)]
  have hβ₀ : 0 < lowRadius R := Real.exp_pos _
  have hβ : lowRadius R ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hSqrt, hR₀])
  have hβL := hβ.trans hL
  refine ⟨hβL, ?_⟩
  have hLog₀ : 0 ≤ 1+Real.log (L/lowRadius R) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hβ₀).mpr hβL))
  have hLog : 1+Real.log (L/lowRadius R) ≤ 3*R := by
    rw [Real.log_div (zero_lt_one.trans_le hL).ne' hβ₀.ne', lowRadius, Real.log_exp]
    linarith only [Real.sqrt_nonneg R, hLa, hAR, hR₀]
  have hPoly :
      Real.sqrt ((1+Real.log (L/lowRadius R))^5) ≤ (3*R)^3 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (pow_nonneg hLog₀ 5), ← pow_mul]
    exact (pow_le_pow_left₀ hLog₀ hLog 5).trans (pow_le_pow_right₀ (by linarith only [hRbig]) (by decide))
  have hExp : C*(3*R)^3 ≤ Real.exp (R/10) := by
    have h := hr₀ (R/10) (by linarith only [le_max_right (1600 : ℝ) (10*r₀), ha, hAR])
    calc
      _ = (C*30^3)*(R/10)^3 := by ring
      _ ≤ _ := h
  calc
    _ ≤ lowRadius R * (C*(3*R)^3) := by
      rw [← mul_assoc, mul_comm (lowRadius R) C]
      exact mul_le_mul_of_nonneg_left hPoly (mul_nonneg hC hβ₀.le)
    _ ≤ Real.exp (-19*R/20)*Real.exp (R/10) := by
      apply mul_le_mul ?_ hExp (mul_nonneg hC (by positivity)) (Real.exp_nonneg _)
      exact Real.exp_le_exp.mpr (by linarith only [hSqrt])
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem slot_family_correction_rate {a R C : ℝ} (ha : 16 ≤ a) (hR : a^100 ≤ R) (hC : C ≤ Real.exp a) :
    C * Real.exp (-(9/10)*(⌈a^16⌉₊ : ℝ)*R) ≤ Real.exp (-17*(a^16*R)/20) := by
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have hR₀ : 0 ≤ R := (pow_nonneg (zero_le_one.trans ha₁) 100).trans hR
  have hAR : a ≤ R := (le_self_pow₀ ha₁ (by decide : (100 : ℕ) ≠ 0)).trans hR
  have hBig : 20*a ≤ a^16*R := by
    calc
      _ ≤ a^16*a := mul_le_mul_of_nonneg_right
        ((by norm_num : (20 : ℝ) ≤ 16^16).trans (pow_le_pow_left₀ (by norm_num) ha 16))
        (zero_le_one.trans ha₁)
      _ ≤ _ := mul_le_mul_of_nonneg_left hAR (by positivity)
  have hM := mul_le_mul_of_nonneg_right (Nat.le_ceil (a^16)) hR₀
  calc
    _ ≤ Real.exp a * Real.exp (-(9/10)*(⌈a^16⌉₊ : ℝ)*R) :=
      mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hM, hBig])

theorem slot_family_fit_rate {a C : ℝ} (ha : 16 ≤ a) (hC : C ≤ Real.exp a) :
    C*Real.exp (-(⌈a^8⌉₊ : ℝ)*Real.log a) ≤ Real.exp (-a^5) := by
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have hLog := slot_family_log_lower ha
  have hm : a^8 ≤ (⌈a^8⌉₊ : ℝ)*Real.log a :=
    (Nat.le_ceil _).trans (le_mul_of_one_le_right (by positivity) hLog)
  have hExp : a+a^5 ≤ a^8 := by
    have h1 : a ≤ a^5 := le_self_pow₀ ha₁ (by decide)
    have h2 : 2 ≤ a^3 := (by linarith only [ha] : 2 ≤ a).trans (le_self_pow₀ ha₁ (by decide))
    nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (pow_nonneg (zero_le_one.trans ha₁) 5)]
  calc
    _ ≤ Real.exp a * Real.exp (-(⌈a^8⌉₊ : ℝ)*Real.log a) :=
      mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hm, hExp])

theorem slot_family_coeff_budget {a R : ℝ} (ha : 16 ≤ a) (hR : a^100 ≤ R) :
    Real.exp (((⌈a^8⌉₊ : ℝ)+2+1/16)*R) ≤ Real.exp (4*a^8*R) ∧
    Real.exp a * Real.exp (((⌈a^8⌉₊ : ℝ)+2+1/16)*R)*Real.exp (-17*R/20) ≤
      Real.exp (((⌈a^8⌉₊ : ℝ)+5/4)*R) ∧
    Real.exp (-a^5)+1+Real.exp (((⌈a^8⌉₊ : ℝ)+5/4)*R) ≤ Real.exp (4*a^8*R) := by
  have ha₁ : 1 ≤ a := by linarith only [ha]
  have ha₀ : 0 ≤ a := zero_le_one.trans ha₁
  have hR₀ : 0 ≤ R := (pow_nonneg ha₀ 100).trans hR
  have hAR : a ≤ R := (le_self_pow₀ ha₁ (by decide : (100 : ℕ) ≠ 0)).trans hR
  have hBig : 80*a ≤ 3*R := by
    have h := mul_le_mul_of_nonneg_right ((by norm_num : (80 : ℝ) ≤ 16^99).trans
      (pow_le_pow_left₀ (by norm_num) ha 99)) ha₀
    nlinarith only [h, hR, hR₀]
  have hA8 : 16 ≤ a^8 := ha.trans (le_self_pow₀ ha₁ (by decide))
  have hM := slot_family_ceil_eight ha
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hM, hA8]) hR₀), ?_, ?_⟩
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hBig])
  · let t := ((⌈a^8⌉₊ : ℝ)+5/4)*R
    have ht : 0 ≤ t := mul_nonneg (by positivity) hR₀
    have hOne : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hTiny : Real.exp (-a^5) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg ha₀ 5))
    have hThree : 3 ≤ Real.exp a := by linarith only [Real.add_one_le_exp a, ha]
    calc
      _ ≤ 3 * Real.exp t := by linarith only [hOne, hTiny]
      _ ≤ Real.exp a * Real.exp t := mul_le_mul_of_nonneg_right hThree (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [t]
        have h := mul_le_mul_of_nonneg_right (show (⌈a^8⌉₊ : ℝ)+5/4+1 ≤ 4*a^8 by
          linarith only [hM, hA8]) hR₀
        linarith only [h, hAR]

end QG.Scalar.Measurements.Area.Synthesis
