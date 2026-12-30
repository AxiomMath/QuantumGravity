import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerTransfer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Thermal and transmission majorants for the retained power grid. -/

noncomputable section

open QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.MeshPower

open UpperBands (scale natDiv_le)

def fraction (a b : ℕ) : ℝ := (a : ℝ) / b

theorem fraction_nonneg (a b : ℕ) : 0 ≤ fraction a b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private def beta : ℝ := 628 / 25

private theorem beta_pos : 0 < beta := by norm_num [beta]

private theorem expBeta_sub_one_pos {z : ℝ} (hz : 0 < z) : 0 < Real.exp (beta*z) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos beta_pos hz))

private theorem thermal_compare {z : ℝ} (hz : 0 < z) :
    z * thermal z ≤ z / (Real.exp (beta*z) - 1) := by
  rw [thermal, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left hz.le (expBeta_sub_one_pos hz)
  apply sub_le_sub_right (Real.exp_le_exp.mpr _) _
  apply mul_le_mul_of_nonneg_right _ hz.le
  unfold beta
  linarith [Real.pi_gt_d2]

private theorem planck_weight_le_at_zero {z : ℝ} (hz : 0 < z) :
    z / (Real.exp (beta*z)-1) ≤ 1/beta := by
  apply (div_le_div_iff₀ (expBeta_sub_one_pos hz) beta_pos).2
  linarith [Real.add_one_le_exp (beta*z)]

private theorem planck_weight_decreases {x z : ℝ} (hx : 0 < x) (hxz : x ≤ z) :
    z / (Real.exp (beta*z)-1) ≤ x / (Real.exp (beta*x)-1) := by
  have hz := hx.trans_le hxz
  have hxdiv : 0 ≤ x/z := div_nonneg hx.le hz.le
  have hxdiff : 0 ≤ 1-x/z := sub_nonneg.mpr ((div_le_one hz).2 hxz)
  have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (beta*z))
    hxdiff hxdiv (show (1-x/z)+x/z = 1 by ring)
  change Real.exp ((1-x/z)*0 + (x/z)*(beta*z)) ≤
    (1-x/z)*Real.exp 0 + (x/z)*Real.exp (beta*z) at he
  rw [Real.exp_zero, mul_one, show (1-x/z)*0+(x/z)*(beta*z) = beta*x by
    field_simp [hz.ne']; ring] at he
  apply (div_le_div_iff₀ (expBeta_sub_one_pos hz) (expBeta_sub_one_pos hx)).2
  calc
    _ ≤ z * ((1-x/z)+(x/z)*Real.exp (beta*z)-1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) hz.le
    _ = _ := by field_simp [hz.ne']; ring

private theorem boltzmann_step : Real.exp (-beta/256) ≤ (18131/20000 : ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (628/25)/256) 6
  norm_num [Finset.sum_range_succ] at he
  rw [show -beta/256 = -((628/25)/256) by norm_num [beta], Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

private theorem boltzmann_cell (j : ℕ) :
    Real.exp (-beta*freq j) ≤ (18131/20000 : ℝ)^j := by
  rw [show -beta*freq j = (j : ℝ)*(-beta/256) by unfold freq; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le boltzmann_step _

def weightNum : ℕ → ℕ
  | 0 => 25
  | j+1 => (j+1)*18131^(j+1)

def weightDen : ℕ → ℕ
  | 0 => 628
  | j+1 => 256*(20000^(j+1)-18131^(j+1))

private theorem power_diff_pos {j : ℕ} (hj : 0 < j) : 0 < 20000^j-18131^j := by
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_left (by decide) hj.ne'

theorem weightDen_pos (j : ℕ) : 0 < weightDen j := by
  cases j with
  | zero => decide
  | succ j => exact Nat.mul_pos (by decide) (power_diff_pos (Nat.succ_pos j))

theorem weight_cap {j : ℕ} {z : ℝ} (hz : 0 < z) (hlo : freq j ≤ z) :
    z*thermal z ≤ fraction (weightNum j) (weightDen j) := by
  refine (thermal_compare hz).trans ?_
  cases j with
  | zero =>
    convert planck_weight_le_at_zero hz using 1
    norm_num [beta, weightNum, weightDen, fraction]
  | succ j =>
      let x := freq (j+1)
      let b := (18131/20000 : ℝ)^(j+1)
      have hx : 0 < x := by unfold x freq; positivity
      have hb : b < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hExp : Real.exp (-beta*x) ≤ b := boltzmann_cell _
      have hExpPos : 0 < 1 - Real.exp (-beta*x) := sub_pos.mpr (hExp.trans_lt hb)
      refine (planck_weight_decreases hx hlo).trans ?_
      have hfrac : x/(Real.exp (beta*x)-1) = x * (Real.exp (-beta*x)/(1-Real.exp (-beta*x))) := by
        rw [show -beta*x = -(beta*x) by ring, Real.exp_neg]
        have hP := (Real.exp_pos (beta*x)).ne'
        have hD := (expBeta_sub_one_pos hx).ne'
        have hinv : 1 - (Real.exp (beta*x))⁻¹ ≠ 0 := by
          simpa only [show -beta*x = -(beta*x) by ring, Real.exp_neg] using hExpPos.ne'
        field_simp [hP, hD, hinv]
      rw [hfrac]
      calc
        _ ≤ x*(b/(1-b)) := by
          apply mul_le_mul_of_nonneg_left _ hx.le
          apply (div_le_div_iff₀ hExpPos (sub_pos.mpr hb)).2
          nlinarith only [hExp]
        _ = _ := by
          have hpow : 18131^(j+1) ≤ (20000 : ℕ)^(j+1) :=
            (Nat.sub_pos_iff_lt.mp (power_diff_pos (Nat.succ_pos j))).le
          have hne : (1 : ℝ) - b ≠ 0 := (sub_pos.mpr hb).ne'
          unfold x b freq fraction weightNum weightDen at *
          push_cast [Nat.cast_sub hpow]
          rw [div_pow]
          have e : (20000 : ℝ)^(j+1) ≠ 0 := by positivity
          field_simp [e]

def transferCut : ℕ → ℕ
  | 0 => 16
  | 1 => 50
  | 2 => 69
  | 3 => 120
  | _ => 176

def derivativeAt (k j : ℕ) : ℕ :=
  if j ≤ transferCut k then derivative k j else 0

def gammaNum (j : ℕ) : ℕ := 8*j^2*scale^2

def gammaDen (k j : ℕ) : ℕ :=
  max (gammaNum j) (256^2*(derivativeAt k j)^2)

theorem gammaNum_pos {j : ℕ} (hj : 0 < j) : 0 < gammaNum j := by
  have h : 0 < scale := by decide
  unfold gammaNum
  positivity

theorem gammaDen_pos (k : ℕ) {j : ℕ} (hj : 0 < j) : 0 < gammaDen k j :=
  (gammaNum_pos hj).trans_le (le_max_left _ _)

theorem gamma_cap (F : Barrier) (s : Species) {k l j : ℕ} (hkl : k ≤ l)
    (hk : s ≠ .scalar → 2 ≤ k) (hj : 0 < j) {z : ℝ} (hz : 0 < z) (hzz : z ≤ freq j) :
    Γ F s l z ≤ fraction (gammaNum j) (gammaDen k j) := by
  rcases le_total (256^2*(derivativeAt k j)^2) (gammaNum j) with h | h
  · rw [gammaDen, max_eq_left h, fraction, div_self (by exact_mod_cast (gammaNum_pos hj).ne')]
    exact (transmission_bounds F (fun hs => (hk hs).trans hkl) hz).2
  · have hv : 0 < derivativeAt k j := by
      by_contra! hn
      have hzero : derivativeAt k j = 0 := by omega
      have he := (gammaNum_pos hj).trans_le h
      simp [hzero] at he
    have hcut : j ≤ transferCut k := by
      by_contra hnc
      simp [derivativeAt, hnc] at hv
    have hd : derivativeAt k j = derivative k j := by simp [derivativeAt, hcut]
    have hsq : z^2 ≤ (freq j)^2 := pow_le_pow_left₀ hz.le hzz _
    have hv' : (derivativeAt k j : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    refine (gamma_le_div F s hkl hk hz hzz (hd ▸ hv)).trans ?_
    rw [← hd]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (sq_nonneg _)).trans_eq ?_
    rw [gammaDen, max_eq_right h, fraction]
    norm_num [gammaNum, UpperBands.scaled, freq, scale]
    field_simp
    norm_num

def powerNum (j₀ j₁ : ℕ) : ℕ := gammaNum j₁ * weightNum j₀
def powerDen (k j₀ j₁ : ℕ) : ℕ := gammaDen k j₁ * weightDen j₀

theorem powerDen_pos (k j₀ : ℕ) {j₁ : ℕ} (h : 0 < j₁) : 0 < powerDen k j₀ j₁ :=
  Nat.mul_pos (gammaDen_pos k h) (weightDen_pos j₀)

theorem power_cap (F : Barrier) (s : Species) {k l j₀ j₁ : ℕ} (hkl : k ≤ l)
    (hk : s ≠ .scalar → 2 ≤ k) (h₁ : 0 < j₁)
    {z : ℝ} (hz : 0 < z) (hlo : freq j₀ ≤ z) (hhi : z ≤ freq j₁) :
    z*(Γ F s l z*thermal z) ≤ fraction (powerNum j₀ j₁) (powerDen k j₀ j₁) := by
  rw [show z*(Γ F s l z*thermal z) = Γ F s l z*(z*thermal z) by ring]
  refine (mul_le_mul (gamma_cap F s hkl hk h₁ hz hhi) (weight_cap hz hlo)
    (mul_nonneg hz.le (inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (by positivity))))) (fraction_nonneg _ _)).trans_eq ?_
  simp only [fraction, powerNum, powerDen, Nat.cast_mul, div_mul_div_comm]

def budgetScale : ℕ := 10^12

def budgetCeil (a b : ℕ) : ℕ := a*budgetScale/b+1

theorem budgetCeil_le (a b : ℕ) (hb : 0 < b) :
    fraction a b ≤ fraction (budgetCeil a b) budgetScale := by
  have h := Nat.lt_div_mul_add (a := a*budgetScale) hb
  have hs : 0 < (budgetScale : ℝ) := by norm_num [budgetScale]
  have h₁ : 0 < (b : ℝ) := by exact_mod_cast hb
  have h₂ : (a : ℝ)*budgetScale ≤ ((a*budgetScale/b : ℕ) : ℝ)*b+b := by
    exact_mod_cast h.le
  unfold fraction budgetCeil
  apply (div_le_div_iff₀ h₁ hs).mpr
  push_cast
  linarith

def stride : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 8
  | _ => 16

theorem stride_pos (k : ℕ) : 0 < stride k := by
  unfold stride
  split <;> decide

def cellBudget (k j : ℕ) : ℕ :=
  let j₀ := stride k * j
  let j₁ := stride k * (j+1)
  budgetCeil (powerNum j₀ j₁) (powerDen k j₀ j₁)

def sumBudget (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumBudget k n + stride k * cellBudget k n

end QG.Scalar.Barriers.MeshPower
