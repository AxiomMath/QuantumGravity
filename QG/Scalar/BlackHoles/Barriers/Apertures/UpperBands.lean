import QG.Scalar.BlackHoles.Barriers.Apertures.UpperBandsPointwise
import QG.Scalar.BlackHoles.Barriers.Apertures.FiniteBandsReduction

/-! One-sided power and entropy contributions of the retained degrees 7 through 17. -/

noncomputable section
set_option maxRecDepth 512
set_option maxHeartbeats 300000
set_option Elab.async false
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal

namespace QG.Scalar.Barriers.UpperBands

attribute [local irreducible] derivativeFrom

def budgetScale : ℕ := 10^24

/-- Rounding up a nonnegative quotient in multiples of the inverse budget scale. -/
def budgetCeil (a b : ℕ) : ℕ := a*budgetScale/b+1

private theorem budgetCeil_le (a b : ℕ) (hb : 0 < b) :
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

private theorem fraction_nonneg (a b : ℕ) : 0 ≤ fraction a b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

inductive Rate where
  | power
  | entropy

def Rate.integrand : Rate → ℝ → ℝ → ℝ
  | .power => fun z r => z*r
  | .entropy => fun _ r => boson r

def cellBudget (e : Rate) (k j : ℕ) : ℕ := match e with
  | .power => budgetCeil (powerNum k j) (powerDen k j)
  | .entropy => 36*budgetCeil (occupationNum k j) (occupationDen k j)+10^9

def sumBudget (e : Rate) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumBudget e k n+cellBudget e k n

private theorem cell_integrand_le (e : Rate) (F : Barrier) (s : Species)
    {k l j : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hv : 0 < derivativeFrom k 0 radialCells)
    {z : ℝ} (hz : 0 < z) (hlo : freq j ≤ z) (hhi : z ≤ freq (j+1)) :
    e.integrand z (Γ F s l z*thermal z)/(2*Real.pi) ≤
      fraction (cellBudget e k j) budgetScale/6 := by
  have hnorm : (6 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_d2]
  have hbudget : e.integrand z (Γ F s l z*thermal z) ≤ fraction (cellBudget e k j) budgetScale := by
    cases e with
    | power =>
        exact (power_cap F s hk hkl hz hlo hhi).trans
          (budgetCeil_le _ _ (powerDen_pos k j))
    | entropy =>
        refine (entropy_cap F s hk hkl hv hz hlo hhi).trans
          ((add_le_add_left (mul_le_mul_of_nonneg_left
          (budgetCeil_le _ _ (occupationDen_pos hv j)) (by norm_num : (0 : ℝ) ≤ 36)) _
            ).trans_eq ?_)
        norm_num [fraction, cellBudget, budgetScale]
        ring
  exact (div_le_div_of_nonneg_right hbudget (by positivity)).trans
    (div_le_div_of_nonneg_left (fraction_nonneg _ _) (by norm_num) hnorm)

private theorem freq_mono : Monotone freq := by
  intro a b hab
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact div_le_div_of_nonneg_right h (by norm_num)

private theorem cells_integral_le (e : Rate) (F : Barrier) (s : Species)
    {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) (hv : 0 < derivativeFrom k 0 radialCells) (n : ℕ) :
    (∫⁻ z in Ioc 0 (freq n), ENNReal.ofReal (e.integrand z (Γ F s l z*thermal z)/(2*Real.pi))) ≤
      ENNReal.ofReal (fraction (sumBudget e k n) (6*128*budgetScale)) := by
  induction n with
  | zero => simp [sumBudget, freq, fraction]
  | succ j ih =>
      have h0 : 0 ≤ freq j := by unfold freq; positivity
      have h1 : freq j ≤ freq (j+1) := freq_mono (Nat.le_succ _)
      let g (z : ℝ) := ENNReal.ofReal (e.integrand z (Γ F s l z*thermal z)/(2*Real.pi))
      let B := fraction (cellBudget e k j) budgetScale/6
      have hB : 0 ≤ B := div_nonneg (fraction_nonneg _ _) (by norm_num)
      have hcell : (∫⁻ z in Ioc (freq j) (freq (j+1)), g z) ≤
          ENNReal.ofReal (fraction (cellBudget e k j) (6*128*budgetScale)) := by
        calc
          _ ≤ ∫⁻ _ in Ioc (freq j) (freq (j+1)), ENNReal.ofReal B := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (μ := volume)
              (measurableSet_Ioc (a := freq j) (b := freq (j+1)))] with z hz
            exact ENNReal.ofReal_le_ofReal
              (cell_integrand_le e F s hk hkl hv (h0.trans_lt hz.1) hz.1.le hz.2)
          _ = _ := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hB]
            congr 1
            unfold B fraction freq
            push_cast
            ring
      change (∫⁻ z in Ioc 0 (freq (j+1)), g z) ≤ _
      rw [← Ioc_union_Ioc_eq_Ioc h0 h1,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      refine (add_le_add ih hcell).trans_eq ?_
      rw [← ENNReal.ofReal_add (fraction_nonneg _ _) (fraction_nonneg _ _)]
      congr 1
      simp [sumBudget, fraction, add_div]

/-- Upper part of the retained finite-band sector, with each magnetic sublevel. -/
def sector (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Icc 7 17, ((2*l+1 : ℕ) : ℝ≥0∞) *
    ∫⁻ z in Ioc (finiteBandCut l) (3/2), ENNReal.ofReal (φ z (Γ F s l z*thermal z)/(2*Real.pi))

/-- Degrees seven through seventeen, with the same parity convention as the finite band. -/
def rate (F : Barrier) (φ : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  sector F φ .scalar + 2*sector F φ .odd

def group (l : ℕ) : ℕ := min l 9

attribute [local irreducible] sumBudget

private theorem one_degree_le (e : Rate) (F : Barrier) (s : Species)
    (hfirst : ∀ k, 7 ≤ k → k ≤ 9 → 0 < derivativeFrom k 0 radialCells) {l : ℕ} (hl : 7 ≤ l) :
    (∫⁻ z in Ioc (finiteBandCut l) (3/2),
      ENNReal.ofReal (e.integrand z (Γ F s l z*thermal z)/(2*Real.pi))) ≤
      ENNReal.ofReal (fraction (sumBudget e (group l) 192) (6*128*budgetScale)) := by
  have h₀ : 7 ≤ group l := le_min hl (by decide)
  have h₁ : group l ≤ 9 := min_le_right _ _
  have hcap := cells_integral_le e F s ((by decide : 2 ≤ 7).trans h₀)
    (min_le_left l 9) (hfirst _ h₀ h₁) 192
  rw [show freq 192 = (3/2 : ℝ) by norm_num [freq]] at hcap
  exact (lintegral_mono_set (Ioc_subset_Ioc_left (finiteBandCut_pos l).le)).trans hcap

def sectorBudget (e : Rate) : ℕ :=
  ∑ l ∈ Finset.Icc 7 17, (2*l+1)*sumBudget e (group l) 192

private theorem sector_le (e : Rate) (F : Barrier) (s : Species)
    (hfirst : ∀ k, 7 ≤ k → k ≤ 9 → 0 < derivativeFrom k 0 radialCells) :
    sector F e.integrand s ≤ ENNReal.ofReal (fraction (sectorBudget e) (6*128*budgetScale)) := by
  unfold sector sectorBudget
  calc
    _ ≤ ∑ l ∈ Finset.Icc 7 17, ((2*l+1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (fraction (sumBudget e (group l) 192) (6*128*budgetScale)) := by
      apply Finset.sum_le_sum
      intro l hl
      exact mul_le_mul' le_rfl (one_degree_le e F s hfirst (Finset.mem_Icc.mp hl).1)
    _ = ∑ l ∈ Finset.Icc 7 17,
        ENNReal.ofReal (fraction ((2*l+1)*sumBudget e (group l) 192) (6*128*budgetScale)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp [fraction, mul_div_assoc]
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => fraction_nonneg _ _)]
      simp [fraction, Finset.sum_div, Nat.cast_sum]

attribute [local irreducible] sectorBudget

theorem rate_le (e : Rate) (F : Barrier)
    (hfirst : ∀ k, 7 ≤ k → k ≤ 9 → 0 < derivativeFrom k 0 radialCells) :
    rate F e.integrand ≤ ENNReal.ofReal (fraction (3*sectorBudget e) (6*128*budgetScale)) := by
  unfold rate
  refine (add_le_add (sector_le e F .scalar hfirst) (mul_le_mul' le_rfl (sector_le e F .odd hfirst))).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (fraction_nonneg _ _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (fraction_nonneg _ _))]
  congr 1
  simp [fraction]
  ring

theorem power_lt_of_checks (F : Barrier)
    (hfirst : ∀ k, 7 ≤ k → k ≤ 9 → 0 < derivativeFrom k 0 radialCells)
    (hbudget : 3*sectorBudget .power < 30720000000000) :
    rate F (fun z r => z*r) < ENNReal.ofReal (4/10^14) := by
  refine (rate_le .power F hfirst).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
  norm_num [fraction, budgetScale]
  have h : (3*sectorBudget .power : ℕ) < 30720000000000 := hbudget
  have h' : (↑(3*sectorBudget .power : ℕ) : ℝ) < 30720000000000 := by exact_mod_cast h
  push_cast at h'
  linarith

theorem entropy_lt_of_checks (F : Barrier)
    (hfirst : ∀ k, 7 ≤ k → k ≤ 9 → 0 < derivativeFrom k 0 radialCells)
    (hbudget : 3*sectorBudget .entropy < 3072000000000000) :
    rate F (fun _ r => boson r) < ENNReal.ofReal (4/10^12) := by
  refine (rate_le .entropy F hfirst).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
  norm_num [fraction, budgetScale]
  have h : (3*sectorBudget .entropy : ℕ) < 3072000000000000 := hbudget
  have h' : (↑(3*sectorBudget .entropy : ℕ) : ℝ) < 3072000000000000 := by exact_mod_cast h
  push_cast at h'
  linarith

end QG.Scalar.Barriers.UpperBands
