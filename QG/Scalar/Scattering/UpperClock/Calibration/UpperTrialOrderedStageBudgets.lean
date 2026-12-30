import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStage

/-! Simultaneous choices for the three classical ordered cone budgets. -/

noncomputable section
open Filter Set
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion

def trialOrderedStageReserveCap (a pCap : ℝ) (b j : ℕ) : ℝ :=
  trialOrderedStageBias j * pCap + 64 * trialOrderedStageBeta a j + 64 / (b : ℝ)

structure TrialOrderedStageBudgets (τ a pCap : ℝ) (b j : ℕ) : Prop where
  exterior : pCap + trialOrderedStageReserveCap a pCap b j ≤ τ
  far : trialOrderedStageGamma j * pCap + trialOrderedStageReserveCap a pCap b j +
    4 * trialOrderedStageGamma j ≤ 1 / trialOrderedStageHeight b
  near : 2 * trialOrderedStageGamma j * trialOrderedStageAccuracy j * pCap +
    trialOrderedStageAccuracy j ^ 2 * trialOrderedStageReserveCap a pCap b j ≤
      trialOrderedStageGamma j / (8 * trialOrderedStageHeight b)

private theorem stageHeight_one_le (b : ℕ) : 1 ≤ trialOrderedStageHeight b :=
  (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)

private theorem stageHeight_div_le {b : ℕ} (hb : 1 ≤ b) :
    trialOrderedStageHeight b / (b : ℝ) ≤ 4 / Real.sqrt b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb'
  have hroot : 1 ≤ Real.sqrt (b : ℝ) := by
    apply (Real.le_sqrt zero_le_one hb₀.le).2
    simpa only [one_pow] using hb'
  have hroot' : Real.sqrt (2 + (b : ℝ)) ≤ 2 * Real.sqrt b := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hb₀.le]
    linarith
  have hx : 0 < 2 + (b : ℝ) := by positivity
  have hlog : Real.log (2 + (b : ℝ)) ≤ 4 * Real.sqrt b := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
    rw [Real.log_sqrt hx.le] at h
    linarith
  have hh : trialOrderedStageHeight b ≤ 4 * Real.sqrt b :=
    max_le (by linarith) hlog
  calc
    _ ≤ 4 * Real.sqrt (b : ℝ) / b := div_le_div_of_nonneg_right hh hb₀.le
    _ = _ := by
      have hs : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.2 hb₀).ne'
      apply (div_eq_div_iff hb₀.ne' hs).2
      rw [mul_assoc, Real.mul_self_sqrt hb₀.le]

private theorem stageHeight_exp_le {B b j : ℕ} (hb : b ≤ B + j) (hj : B + 4 ≤ j) :
    trialOrderedStageHeight b * Real.exp (-Real.sqrt j) ≤ 512 / (j : ℝ) := by
  have hB : (B : ℝ) + 4 ≤ j := by exact_mod_cast hj
  have hbj : (b : ℝ) ≤ (B : ℝ) + j := by exact_mod_cast hb
  have hj₀ : 0 < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hh : trialOrderedStageHeight b ≤ 2 * (j : ℝ) := by
    apply max_le
    · linarith [Nat.cast_nonneg (α := ℝ) B]
    · linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + (b : ℝ))]
  have hbase : Real.sqrt (j : ℝ) / 4 ≤ Real.exp (Real.sqrt j / 4) := by
    linarith [Real.add_one_le_exp (Real.sqrt (j : ℝ) / 4)]
  have hExp : (j : ℝ) ^ 2 / 256 ≤ Real.exp (Real.sqrt j) := calc
    _ = (Real.sqrt (j : ℝ) / 4) ^ 4 := by
      rw [div_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hj₀.le]
      norm_num
    _ ≤ Real.exp (Real.sqrt (j : ℝ) / 4) ^ 4 := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  have hInv : Real.exp (-Real.sqrt j) ≤ 256 / (j : ℝ) ^ 2 := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) hExp
  calc
    _ ≤ (2 * (j : ℝ)) * (256 / (j : ℝ) ^ 2) :=
      mul_le_mul hh hInv (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp; norm_num

private theorem stageGamma_eq_exp (j : ℕ) :
    trialOrderedStageGamma j = Real.exp (-500 * (j : ℝ) ^ (3 / 4 : ℝ)) := by
  rw [trialOrderedStageGamma, bandScale, zpow_neg]
  change (Real.exp ((j : ℝ) ^ (3 / 4 : ℝ)) ^ (500 : ℕ))⁻¹ = _
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  push_cast
  congr 1
  ring

private theorem stageRates {j : ℕ} (hj : 5 ≤ j) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    let t := Real.exp (-Real.sqrt j)
    trialOrderedStageBias j ∈ Icc (0 : ℝ) (6 * t) ∧
    trialOrderedStageBeta a j ∈ Icc (0 : ℝ) t ∧
    trialOrderedStageGamma j ≤ t ∧ trialOrderedStageAccuracy j ≤ t ∧
    trialOrderedStageAccuracy j ^ 2 / trialOrderedStageGamma j ≤ t := by
  let x : ℝ := j
  let u := x ^ (3 / 4 : ℝ)
  let t := Real.exp (-Real.sqrt x)
  have hx : 5 ≤ x := by dsimp [x]; exact_mod_cast hj
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : 1 ≤ x := by linarith
  have hux : u ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hsu : Real.sqrt x ≤ u := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hsx : Real.sqrt x ≤ x / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr (show 4 ≤ x by linarith))]
  have hfour : 125 * x ≤ x ^ 4 := by
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hx 3
    nlinarith [mul_le_mul_of_nonneg_right hcube hx₀]
  have hden : (1 / 2 : ℝ) ≤ 1 - 3 * Real.exp (-x) := by
    have he : (6 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have h := (div_le_iff₀ (Real.exp_pos x)).2 (show 3 ≤ 1 / 2 * Real.exp x by linarith)
    linarith
  have hBias : trialOrderedStageBias j ∈ Icc (0 : ℝ) (6 * t) := by
    have hd₀ : 0 < 1 - 3 * Real.exp (-x) := by linarith
    have he : Real.exp (-x) ≤ t := Real.exp_le_exp.mpr (by linarith)
    change 3 * Real.exp (-x) / (1 - 3 * Real.exp (-x)) ∈ Icc (0 : ℝ) (6 * t)
    refine ⟨div_nonneg (by positivity) hd₀.le, (div_le_iff₀ hd₀).2 ?_⟩
    have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ 6 * t by positivity [t])
    linarith
  have hBeta : trialOrderedStageBeta a j ∈ Icc (0 : ℝ) t := by
    have hsa : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha.2
    have he : Real.exp (-x / 2) ≤ t := Real.exp_le_exp.mpr (by linarith)
    change Real.sqrt a * Real.exp (-x / 2) ∈ Icc (0 : ℝ) t
    exact ⟨by positivity, (mul_le_of_le_one_left (Real.exp_pos _).le hsa).trans he⟩
  refine ⟨hBias, hBeta, ?_, ?_, ?_⟩
  · rw [stageGamma_eq_exp]
    change Real.exp (-500 * u) ≤ t
    exact Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg x])
  · change Real.exp (-8 * x ^ 4) ≤ t
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [trialOrderedStageAccuracy, stageGamma_eq_exp, ← Real.exp_nat_mul, ← Real.exp_sub]
    change Real.exp (2 * (-8 * x ^ 4) - -500 * u) ≤ t
    exact Real.exp_le_exp.mpr (by linarith)

/-- The same stage pays for all three regions. `τ` can be any positive
budget at most the exterior-sine threshold. -/
theorem trialOrderedStageBudgets_of_bounds {τ a pCap : ℝ} {b j : ℕ}
    (hτ : 0 < τ) (hτMax : τ ≤ 7 / 18432) (ha : a ∈ Icc (0 : ℝ) 1)
    (hp : pCap ∈ Icc (0 : ℝ) (τ / 2)) (hj : 5 ≤ j)
    (hExp : trialOrderedStageHeight b * Real.exp (-Real.sqrt j) ≤ τ / 280)
    (hReserve : trialOrderedStageHeight b / (b : ℝ) ≤ τ / 256) :
    TrialOrderedStageBudgets τ a pCap b j := by
  let h := trialOrderedStageHeight b
  let t := Real.exp (-Real.sqrt j)
  let γ := trialOrderedStageGamma j
  let ε := trialOrderedStageAccuracy j
  let r := trialOrderedStageReserveCap a pCap b j
  have hh₁ : 1 ≤ h := stageHeight_one_le b
  have hh : 0 < h := zero_lt_one.trans_le hh₁
  have hγ₀ : 0 < γ := trialOrderedStageGamma_pos j
  have hγ₁ : 0 ≤ γ := hγ₀.le
  have ht : 0 ≤ t := (Real.exp_pos _).le
  obtain ⟨hBias, hBeta, hGamma, hAccuracy, hRatio⟩ := stageRates hj ha
  have hp₁ : pCap ≤ 1 := by linarith [hp.2]
  have hr₀ : 0 ≤ r := by
    exact add_nonneg (add_nonneg (mul_nonneg hBias.1 hp.1) (mul_nonneg (by norm_num) hBeta.1))
      (by positivity)
  have hrh : h * r ≤ 70 * (h * t) + 64 * (h / (b : ℝ)) := by
    have hbp := (mul_le_of_le_one_right hBias.1 hp₁).trans hBias.2
    have hβ := mul_le_mul_of_nonneg_left hBeta.2 (show (0 : ℝ) ≤ 64 by norm_num)
    have hr : r ≤ 70 * t + 64 / (b : ℝ) := by dsimp [r, trialOrderedStageReserveCap]; linarith
    calc
      _ ≤ h * (70 * t + 64 / (b : ℝ)) := mul_le_mul_of_nonneg_left hr hh.le
      _ = _ := by ring
  have hext : pCap + r ≤ τ := by
    have hr := mul_le_mul_of_nonneg_right hh₁ hr₀
    linarith [hp.2]
  have hr₁ : r ≤ 1 := by linarith [hp.1]
  have hFar : γ * pCap + r + 4 * γ ≤ 1 / h := by
    apply (le_div_iff₀ hh).2
    have hγp := (mul_le_of_le_one_right hγ₁ hp₁).trans hGamma
    have hMul := mul_le_mul_of_nonneg_left hγp hh.le
    have hMul' := mul_le_mul_of_nonneg_left hGamma hh.le
    nlinarith
  have hNear : 2 * γ * ε * pCap + ε ^ 2 * r ≤ γ / (8 * h) := by
    have hεp := (mul_le_of_le_one_right (show 0 ≤ ε from (Real.exp_pos _).le) hp₁).trans hAccuracy
    have hRatio' := (mul_le_of_le_one_right (div_nonneg (sq_nonneg ε) hγ₁) hr₁).trans hRatio
    have hSmall : 2 * ε * pCap + (ε ^ 2 / γ) * r ≤ 1 / (8 * h) := by
      apply (le_div_iff₀ (show 0 < 8 * h by positivity)).2
      have h := mul_le_mul_of_nonneg_right (show 2 * ε * pCap + (ε ^ 2 / γ) * r ≤ 3 * t by
        linarith) hh.le
      nlinarith
    calc
      _ = γ * (2 * ε * pCap + (ε ^ 2 / γ) * r) := by field_simp
      _ ≤ γ * (1 / (8 * h)) := mul_le_mul_of_nonneg_left hSmall hγ₁
      _ = _ := by ring
  exact ⟨hext, hFar, hNear⟩

private theorem reserve_linear (b : ℕ → ℕ) (hstep : ∀ j, b (j + 1) ≤ b j + 1) :
    ∀ j, b j ≤ b 0 + j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => exact (hstep j).trans (by omega)

/-- Fix the exterior tolerance, then choose the lower reserve threshold.
For the supplied uniform mass constant `C`, choose the shell size bound `a₀`.
One first active stage then pays all three budgets uniformly for `0 < a ≤ a₀`.
The mass supplier uses `|P_q| ≤ (C * sqrt a) * a³` for both copies. -/
theorem trialOrderedStageBudgets_choose {τ : ℝ} (hτ : 0 < τ) (hτMax : τ ≤ 7 / 18432) :
    ∃ reserveStart : ℕ, 1 ≤ reserveStart ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ b : ℕ → ℕ,
        Tendsto b atTop atTop → (∀ j, b (j + 1) ≤ b j + 1) →
        ∃ J : ℕ, 5 ≤ J ∧ ∀ j ≥ J, reserveStart ≤ b j ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
          TrialOrderedStageBudgets τ a (C * Real.sqrt a) (b j) j := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((1024 / τ) ^ 2)
  let reserveStart := N₀ + 1
  refine ⟨reserveStart, by dsimp [reserveStart]; omega, ?_⟩
  intro C hC
  let x := τ / (2 * (C + 1))
  let a₀ := min 1 (x ^ 2)
  have hx : 0 < x := div_pos hτ (by positivity)
  refine ⟨a₀, lt_min zero_lt_one (pow_pos hx 2), min_le_left _ _, ?_⟩
  intro b hb hstep
  obtain ⟨Jb, hJb⟩ := eventually_atTop.1 (tendsto_atTop.1 hb reserveStart)
  obtain ⟨N, hN⟩ := exists_nat_ge (143360 / τ)
  let J := max 5 (max Jb (max (b 0 + 4) N))
  refine ⟨J, le_max_left _ _, ?_⟩
  intro j hj
  have hj' : 5 ≤ j := (le_max_left _ _).trans hj
  have hJ' : max Jb (max (b 0 + 4) N) ≤ j := (le_max_right _ _).trans hj
  have hb' : reserveStart ≤ b j := hJb j ((le_max_left _ _).trans hJ')
  have hB : b 0 + 4 ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hJ'
  have hNj : N ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hJ'
  refine ⟨hb', ?_⟩
  intro a ha
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.trans (min_le_left _ _)⟩
  have hSa : Real.sqrt a ≤ x := Real.sqrt_le_iff.2 ⟨hx.le, ha.2.trans (min_le_right _ _)⟩
  have hp : C * Real.sqrt a ∈ Icc (0 : ℝ) (τ / 2) := by
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (C + 1) * x := mul_le_mul (by linarith) hSa (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by dsimp [x]; field_simp
  have hExp := stageHeight_exp_le (reserve_linear b hstep j) hB
  have hNj' : (N : ℝ) ≤ j := by exact_mod_cast hNj
  have hExp' : 512 / (j : ℝ) ≤ τ / 280 := by
    have hj₀ : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    apply (div_le_iff₀ hj₀).2
    have h := (div_le_iff₀ hτ).1 (hN.trans hNj')
    linarith
  have hb₀ : 1 ≤ b j := (by dsimp [reserveStart]; omega : 1 ≤ reserveStart).trans hb'
  have hbN : (N₀ : ℝ) ≤ (b j : ℝ) := by
    exact_mod_cast (by dsimp [reserveStart] at hb'; omega : N₀ ≤ b j)
  have hRoot : 1024 / τ ≤ Real.sqrt (b j : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact hN₀.trans hbN
  have hReserve : 4 / Real.sqrt (b j : ℝ) ≤ τ / 256 := by
    have hbs : (0 : ℝ) < b j := by exact_mod_cast (by omega : 0 < b j)
    apply (div_le_iff₀ (Real.sqrt_pos.2 hbs)).2
    have h := (div_le_iff₀ hτ).1 hRoot
    linarith
  exact trialOrderedStageBudgets_of_bounds hτ hτMax ha' hp hj' (hExp.trans hExp')
    ((stageHeight_div_le hb₀).trans hReserve)

/-- Apply the selected budgets with the uniform mass cap in the manuscript's
power `a^(7/2)`. The remaining inputs concern the actual compressed symbols. -/
theorem trialOrderedStage_cone_of_budgets (c : Constants) (F : Profiles) {j b : ℕ} (hj : 5 ≤ j)
    {y : Amp} (hy : Amplitude y) {τ a C : ℝ} (ha : 0 < a) (hτ : τ ≤ 7 / 18432)
    (hBudgets : TrialOrderedStageBudgets τ a (C * Real.sqrt a) b j)
    (hv : normAmp y ^ 2 ∈ Icc (a / 2) (2 * a))
    (φ χ clip : ℝ → ℝ) (H : ℝ[X]) (mass extra reserve profile : Fin 2 → ℝ)
    (hφzero : ∀ x ≤ 1 / 16, φ x = 0)
    (hχzero : ∀ x ≤ 0, χ x = 0) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hClip : ∀ x ≤ 4 * a, clip x = 1)
    (hH : ∀ i, H.eval (trialOrderedMeasuredSlack a (trialOrderedStageHeight b) clip y
      (trialOrderedStageCopies c F j mass extra reserve profile i)) ∈ Icc (0 : ℝ) 1)
    (hApprox : ∀ i, let h := trialOrderedStageHeight b
      let L := trialOrderedMeasuredSlack a h clip y
        (trialOrderedStageCopies c F j mass extra reserve profile i)
      |H.eval L - χ (h * L / a ^ 3 - 1)| ≤ trialOrderedStageAccuracy j)
    (hP : -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤ mass 0)
    (hCap : ∀ i, |mass i| ≤ C * a ^ (7 / 2 : ℝ))
    (hE : ∀ i, |extra i| ≤ (4 * a) ^ 3)
    (hEν : ∀ i, |reserve i| ≤ (4 * a) ^ 3 / (b : ℝ))
    (hA : ∀ i, |profile i| ≤ 1) :
    -(1 - trialOrderedStageGamma j / 2) * ((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
      trialOrderedMeasuredTwo a (trialOrderedStageHeight b) (trialOrderedStageBias j)
        (trialOrderedStageGamma j) (trialOrderedStageBeta a j) φ χ clip H y
        (trialOrderedStageCopies c F j mass extra reserve profile) := by
  have hPow : a ^ (7 / 2 : ℝ) = Real.sqrt a * a ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add ha]
    congr 1
    norm_num
  have hMass (i : Fin 2) : |mass i| ≤ (C * Real.sqrt a) * a ^ 3 := by
    rw [mul_assoc, ← hPow]
    exact hCap i
  exact trialOrderedStage_cone c F (by omega) hy ha hv φ χ clip H mass extra reserve profile
    hφzero hχzero hχrange hClip hH hApprox hP hMass hE hEν hA
    (hBudgets.exterior.trans hτ) hBudgets.far hBudgets.near

end QG.Scalar.Scattering
