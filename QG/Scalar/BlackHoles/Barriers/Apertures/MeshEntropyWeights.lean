import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerWeights
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalHighPointwise

/-! Occupation bounds and optimized Gibbs estimates on the retained mesh. -/

noncomputable section

open QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.MeshEntropy

open MeshPower (fraction fraction_nonneg freq derivative powerNum powerDen powerDen_pos
  weightNum weightDen weight_cap budgetScale budgetCeil budgetCeil_le stride stride_pos)
open UpperBands (scale scaled)

def occupationNum (j₀ j₁ : ℕ) : ℕ :=
  if j₀ = 0 then 8*j₁*scale^2*weightNum 0 else 256*powerNum j₀ j₁

def occupationDen (k j₀ j₁ : ℕ) : ℕ :=
  if j₀ = 0 then 256*(derivative k j₁)^2*weightDen 0 else j₀*powerDen k j₀ j₁

private theorem occupationDen_pos {k j₀ j₁ : ℕ} (h₁ : 0 < j₁)
    (hfirst : j₀ = 0 → 0 < derivative k j₁) : 0 < occupationDen k j₀ j₁ := by
  unfold occupationDen
  split_ifs with h
  · exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (hfirst h) _)) (by decide)
  · exact Nat.mul_pos (Nat.pos_of_ne_zero h) (powerDen_pos k j₀ h₁)

private theorem occupation_cap (F : Barrier) (s : Species) {k l j₀ j₁ : ℕ}
    (hkl : k ≤ l) (hk : s ≠ .scalar → 2 ≤ k) (h₁ : 0 < j₁)
    (hfirst : j₀ = 0 → 0 < derivative k j₁)
    {z : ℝ} (hz : 0 < z) (hlo : freq j₀ ≤ z) (hhi : z ≤ freq j₁) :
    Γ F s l z*thermal z ≤ fraction (occupationNum j₀ j₁) (occupationDen k j₀ j₁) := by
  by_cases hj : j₀ = 0
  · subst j₀
    have hv := hfirst rfl
    have hg := MeshPower.gamma_le_div F s hkl hk hz hhi hv
    have hw := weight_cap hz hlo
    have hp : (0 : ℝ) < derivative k j₁ := by exact_mod_cast hv
    have hd : 0 < (scaled (derivative k j₁))^2 := pow_pos (div_pos hp (by norm_num [scale])) _
    have ha : Γ F s l z*thermal z ≤ (8*z/(scaled (derivative k j₁))^2)*(z*thermal z) := by
      have h := mul_le_mul_of_nonneg_right hg (thermal_pos hz).le
      convert h using 1
      ring
    calc
      _ ≤ _ := ha
      _ ≤ (8*freq j₁/(scaled (derivative k j₁))^2) * fraction (weightNum 0) (weightDen 0) := by
        have hfreq₀ : 0 ≤ freq j₁ := by unfold freq; positivity
        exact mul_le_mul
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by norm_num)) hd.le)
          hw (mul_nonneg hz.le (thermal_pos hz).le) (by positivity)
      _ = _ := by
        norm_num [occupationNum, occupationDen, fraction, scaled, freq, scale, weightNum, weightDen]
        field_simp
        ring
  · have hx : 0 < freq j₀ := by
      unfold freq
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (by norm_num)
    have h := MeshPower.power_cap F s hkl hk h₁ hz hlo hhi
    calc
      _ = (z*(Γ F s l z*thermal z))/z := by field_simp
      _ ≤ fraction (powerNum j₀ j₁) (powerDen k j₀ j₁)/z := div_le_div_of_nonneg_right h hz.le
      _ ≤ fraction (powerNum j₀ j₁) (powerDen k j₀ j₁)/freq j₀ :=
        div_le_div_of_nonneg_left (fraction_nonneg _ _) hx hlo
      _ = _ := by
        simp [occupationNum, occupationDen, hj, fraction, freq]
        have hD : (powerDen k j₀ j₁ : ℝ) ≠ 0 := by exact_mod_cast (powerDen_pos k j₀ h₁).ne'
        have hj' : (j₀ : ℝ) ≠ 0 := by exact_mod_cast hj
        field_simp

def tailNum (m : ℕ) : ℕ := 10^m
def tailDen (m : ℕ) : ℕ := 27^m-10^m

private theorem tailPow_lt {m : ℕ} (hm : 0 < m) : (10 : ℕ)^m < 27^m :=
  Nat.pow_lt_pow_left (by decide) hm.ne'

private theorem tailDen_pos {m : ℕ} (hm : 0 < m) : 0 < tailDen m :=
  Nat.sub_pos_of_lt (tailPow_lt hm)

private theorem gibbs_tail_cap {m : ℕ} (hm : 0 < m) :
    Real.exp (-(m : ℝ))/(1-Real.exp (-(m : ℝ))) ≤ fraction (tailNum m) (tailDen m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : (27/10 : ℝ)^m ≤ Real.exp (m : ℝ) := by
    rw [show (m : ℝ) = (m : ℝ)*1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hsmall : (1 : ℝ) < (27/10 : ℝ)^m := by
    exact one_lt_pow₀ (by norm_num) hm.ne'
  have hpos : 0 < Real.exp (m : ℝ) := Real.exp_pos _
  have hpos' : 0 < Real.exp (m : ℝ) - 1 := sub_pos.mpr (hsmall.trans_le he)
  have hd : 0 < 1-Real.exp (-(m : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm'))
  have hfrac : Real.exp (-(m : ℝ))/(1-Real.exp (-(m : ℝ))) =
      1/(Real.exp (m : ℝ)-1) := by
    rw [Real.exp_neg]
    have hd' : 1-(Real.exp (m : ℝ))⁻¹ ≠ 0 := by simpa only [Real.exp_neg] using hd.ne'
    field_simp [hpos.ne', hpos'.ne', hd']
  rw [hfrac]
  calc
    _ ≤ 1/((27/10 : ℝ)^m-1) :=
      div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hsmall) (sub_le_sub_right he _)
    _ = _ := by
      have hd' := sub_ne_zero.mpr hsmall.ne'
      have hb : (10 : ℝ)^m ≠ 0 := by positivity
      unfold fraction tailNum tailDen
      push_cast [Nat.cast_sub (tailPow_lt hm).le]
      rw [div_pow] at hd' ⊢
      field_simp [hb, hd']

def gibbsBudget (occ m : ℕ) : ℕ :=
  m*occ + budgetCeil (tailNum m) (tailDen m)

def minBudget (occ : ℕ) : ℕ → ℕ
  | 0 => gibbsBudget occ 1
  | n+1 => min (minBudget occ n) (gibbsBudget occ (n+2))

private theorem gibbs_le_budget {occ m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (hocc : r ≤ fraction occ budgetScale) : boson r ≤ fraction (gibbsBudget occ m) budgetScale := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have h := boson_gibbs_le hmp hr
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hocc hmp.le)
    ((gibbs_tail_cap hm).trans (budgetCeil_le _ _ (tailDen_pos hm)))).trans_eq ?_)
  simp [gibbsBudget, fraction, add_div, mul_div_assoc]

private theorem gibbs_le_minBudget {occ : ℕ} (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hocc : r ≤ fraction occ budgetScale) : boson r ≤ fraction (minBudget occ n) budgetScale := by
  have hf : Monotone (fun a => fraction a budgetScale) := by
    intro a b hab
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg _)
  induction n with
  | zero => exact gibbs_le_budget (by decide : 0 < (1 : ℕ)) hr hocc
  | succ n ih =>
      simp only [minBudget, hf.map_min]
      exact le_min ih (gibbs_le_budget (by omega) hr hocc)

def entropyBudget (k j : ℕ) : ℕ :=
  let j₀ := stride k * j
  let j₁ := stride k * (j+1)
  minBudget (budgetCeil (occupationNum j₀ j₁) (occupationDen k j₀ j₁)) 39

/-- The first fine-grid interval at each of the five strides has nonzero transmitted derivative. -/
theorem derivative_first {k : ℕ} (hk : k ≤ 4) : 0 < derivative k (stride k) := by
  interval_cases k <;> decide +kernel

/-- The Gibbs parameter ranges from one to forty, minimized separately on each cell. -/
theorem entropy_cap (F : Barrier) (s : Species) {k l j : ℕ}
    (hkl : k ≤ l) (hk : s ≠ .scalar → 2 ≤ k) (hk₄ : k ≤ 4)
    {z : ℝ} (hz : 0 < z) (hlo : freq (stride k * j) ≤ z) (hhi : z ≤ freq (stride k * (j+1))) :
    boson (Γ F s l z*thermal z) ≤ fraction (entropyBudget k j) budgetScale := by
  have h₁ : 0 < stride k * (j+1) := Nat.mul_pos (stride_pos k) (Nat.succ_pos j)
  have hfirst (h : stride k * j = 0) : 0 < derivative k (stride k * (j+1)) := by
    have hj := (Nat.mul_eq_zero.mp h).resolve_left (stride_pos k).ne'
    simpa [hj] using derivative_first hk₄
  have h := occupation_cap F s hkl hk h₁ hfirst hz hlo hhi
  have hD := occupationDen_pos h₁ hfirst
  have ht := (transmission_bounds F (fun hs => (hk hs).trans hkl) hz).1
  exact gibbs_le_minBudget 39 (mul_pos ht (thermal_pos hz)) (h.trans (budgetCeil_le _ _ hD))

end QG.Scalar.Barriers.MeshEntropy
