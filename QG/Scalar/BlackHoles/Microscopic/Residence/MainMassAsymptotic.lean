import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Scalar bounds for the main-list stopped Euler comparison at the physical mesh. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Microscopic.MainMassAsymptotic

/-- The contact length as a function of the positive mass scale. -/
def contactLength (M : ℝ) : ℝ := (Real.log M) ^ 2

def step (M : ℝ) : ℝ := contactLength M / M ^ 2

def noise (M : ℝ) : ℝ := contactLength M ^ 2 / M

/-- Dividing the unscaled excursion threshold by the mass scale squared. -/
theorem normalized_threshold {M : ℝ} (hM : M ≠ 0) :
    M * contactLength M ^ 2 / M ^ 2 = noise M := by
  unfold noise
  field_simp [hM]

def meanBias (D M : ℝ) : ℝ :=
  (D * contactLength M / M ^ 2 + 22 * Real.exp (-2 * contactLength M)) / M ^ 2

def referenceDefect (E M : ℝ) : ℝ := E * step M ^ 2

/-- The exact stopped Euler budget at matching initial mass. -/
def eulerBudget (S D E M : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (step M * S * noise M + (meanBias D M + referenceDefect E M)) *
    Real.exp ((N : ℝ) * (step M * S)) + noise M

/-- Sum of the clipping union bound and the two excursion bounds. -/
def failureBudget (c M : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * 11 * Real.exp (-4 * contactLength M) + 2 * Real.exp (-c * contactLength M ^ 3)

private theorem contactLength_ge_one {M : ℝ} (hlog : 1 ≤ Real.log M) :
    1 ≤ contactLength M := by
  unfold contactLength
  exact one_le_pow₀ hlog

/-- Uniform deterministic majorant for every stopped horizon of normalized length at most `Y`. -/
theorem eulerBudget_le {Y S D E M : ℝ} {N : ℕ} (hS : 0 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hM : 0 < M) (hlog : 1 ≤ Real.log M) (hN : (N : ℝ) * step M ≤ Y) :
    eulerBudget S D E M N ≤ (Y * (S + D + 22 + E) * Real.exp (Y * S) + 1) * noise M := by
  let L := contactLength M
  have hL₁ : 1 ≤ L := contactLength_ge_one hlog
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hM₁ : 1 ≤ M := by
    rw [← Real.exp_log hM]
    exact Real.one_le_exp (zero_le_one.trans hlog)
  have hM₂ : M ≤ M ^ 2 := le_self_pow₀ hM₁ (by decide)
  have hnoise : 0 ≤ noise M := div_nonneg (sq_nonneg _) hM.le
  have hstep : 0 ≤ step M := div_nonneg hL.le (sq_nonneg _)
  have hY : 0 ≤ Y := (mul_nonneg (Nat.cast_nonneg _) hstep).trans hN
  have hinv : 1 / M ≤ noise M := div_le_div_of_nonneg_right (one_le_pow₀ hL₁) hM.le
  have hinv₂ : 1 / M ^ 2 ≤ noise M :=
    (div_le_div_of_nonneg_left zero_le_one hM hM₂).trans hinv
  have hstepnoise : step M ≤ noise M :=
    (div_le_div_of_nonneg_left hL.le hM hM₂).trans
      (div_le_div_of_nonneg_right (le_self_pow₀ hL₁ (by decide)) hM.le)
  have hlogL : Real.log M ≤ L := le_self_pow₀ hlog (by decide)
  have htail : Real.exp (-2 * L) / L ≤ noise M := calc
    _ ≤ Real.exp (-2 * L) := div_le_self (Real.exp_nonneg _) hL₁
    _ ≤ Real.exp (-Real.log M) := Real.exp_le_exp.mpr (by linarith only [hlogL, hL])
    _ = 1 / M := by rw [Real.exp_neg, Real.exp_log hM, one_div]
    _ ≤ _ := hinv
  let inner := S * noise M + (D / M ^ 2 + 22 * (Real.exp (-2 * L) / L)) + E * step M
  have hinner : 0 ≤ inner := by dsimp only [inner]; positivity
  have hmajor : inner ≤ (S + D + 22 + E) * noise M := by
    have hb : D / M ^ 2 ≤ D * noise M := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv₂ hD
    have he := mul_le_mul_of_nonneg_left hstepnoise hE
    have ht := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 22 by norm_num)
    dsimp only [inner]
    linarith only [hb, he, ht]
  have hfactor : (N : ℝ) * (step M * S * noise M + (meanBias D M + referenceDefect E M)) =
      ((N : ℝ) * step M) * inner := by
    dsimp only [inner, step, meanBias, referenceDefect, L]
    have hlength : contactLength M ≠ 0 := hL.ne'
    field_simp [hM.ne', hlength]
    ring
  have hterm : (N : ℝ) * step M * inner ≤ Y * ((S + D + 22 + E) * noise M) :=
    mul_le_mul hN hmajor hinner hY
  have hexp : Real.exp ((N : ℝ) * (step M * S)) ≤ Real.exp (Y * S) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN hS
  rw [eulerBudget, hfactor]
  calc
    _ ≤ Y * ((S + D + 22 + E) * noise M) * Real.exp (Y * S) + noise M :=
      add_le_add (mul_le_mul hterm hexp (Real.exp_nonneg _)
        (mul_nonneg hY (mul_nonneg (by positivity) hnoise))) le_rfl
    _ = _ := by ring

/-- The normalized excursion threshold tends to zero with growing mass. -/
theorem noise_tendsto_zero : Tendsto noise atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 1 zero_lt_one).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  change (Real.log M) ^ (4 : ℝ) * Real.exp (-(1 : ℝ) * Real.log M) = noise M
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    neg_one_mul, Real.exp_neg, Real.exp_log hM, noise, contactLength, div_eq_mul_inv]
  ring

/-- The literal Euler budget tends to zero uniformly over all eligible horizons. -/
theorem eulerBudget_eventually_lt {Y S D E η : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hη : 0 < η) :
    ∀ᶠ M : ℝ in atTop, ∀ N : ℕ, (N : ℝ) * step M ≤ Y → eulerBudget S D E M N < η := by
  let C := Y * (S + D + 22 + E) * Real.exp (Y * S) + 1
  have hlim : Tendsto (fun M => C * noise M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul noise_tendsto_zero
  have hsmall : ∀ᶠ M : ℝ in atTop, C * noise M < η := hlim.eventually (gt_mem_nhds hη)
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall]
    with M hM hlog hsmall
  exact fun N hN => (eulerBudget_le hS hD hE hM hlog hN).trans_lt hsmall

/-- Every real inverse power bounds the failure budget uniformly over eligible horizons,
with the fixed prefactor `11 * Y + 2`. -/
theorem failureBudget_eventually_le_mul_rpow {c Y : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ N : ℕ, (N : ℝ) * step M ≤ Y →
      failureBudget c M N ≤ (11 * Y + 2) * M ^ (-p) := by
  have hlog₁ := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hlog₂ := Real.tendsto_log_atTop.eventually_ge_atTop (p + 2)
  have hlog₃ := Real.tendsto_log_atTop.eventually_ge_atTop (p / c)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog₁, hlog₂, hlog₃] with M hM h₁ h₂ h₃
  intro N hN
  let x := Real.log M
  let L := contactLength M
  have hx : 0 ≤ x := zero_le_one.trans h₁
  have hL₁ : 1 ≤ L := contactLength_ge_one h₁
  have hL : 0 ≤ L := zero_le_one.trans hL₁
  have htime : (N : ℝ) * L ≤ Y * M ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hM)).mp
    rw [mul_div_assoc]
    exact hN
  have hN' : (N : ℝ) ≤ Y * M ^ 2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hL₁).trans htime
  have hY : 0 ≤ Y := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL (sq_nonneg _))).trans hN
  have hclip : Real.exp (-4 * L) ≤ M ^ (-(p + 2)) := by
    rw [Real.rpow_def_of_pos hM]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left h₂ hx
    change x * (p + 2) ≤ x * x at h
    change -4 * x ^ 2 ≤ x * -(p + 2)
    nlinarith only [h, sq_nonneg x]
  have hcenter : Real.exp (-c * L ^ 3) ≤ M ^ (-p) := by
    rw [Real.rpow_def_of_pos hM]
    apply Real.exp_le_exp.mpr
    have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₃) hx
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hL₁ (show (3 : ℕ) ≠ 0 by decide)) hc.le
    change p * x ≤ x * c * x at h₄
    change c * x ^ 2 ≤ c * L ^ 3 at h₅
    change -c * L ^ 3 ≤ x * -p
    nlinarith only [h₄, h₅]
  have hpow : M ^ 2 * M ^ (-(p + 2)) = M ^ (-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  change (N : ℝ) * 11 * Real.exp (-4 * L) + 2 * Real.exp (-c * L ^ 3) ≤ _
  calc
    _ ≤ Y * M ^ 2 * 11 * M ^ (-(p + 2)) + 2 * M ^ (-p) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hN' (by norm_num)) hclip
        (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hY (sq_nonneg _)) (by norm_num)))
        (mul_le_mul_of_nonneg_left hcenter (by norm_num))
    _ = (11 * Y + 2) * M ^ (-p) := by rw [← hpow]; ring

/-- Every real inverse power eventually bounds the failure budget with unit prefactor. -/
theorem failureBudget_eventually_le_rpow {c Y : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ N : ℕ, (N : ℝ) * step M ≤ Y →
      failureBudget c M N ≤ M ^ (-p) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (11 * Y + 2),
    failureBudget_eventually_le_mul_rpow (Y := Y) hc (p + 1)] with M hM hC hf
  intro N hN
  calc
    _ ≤ (11 * Y + 2) * M ^ (-(p + 1)) := hf N hN
    _ ≤ M * M ^ (-(p + 1)) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hM.le _)
    _ = M ^ (1 : ℝ) * M ^ (-(p + 1)) := by rw [Real.rpow_one]
    _ = M ^ (-p) := by rw [← Real.rpow_add hM]; congr 1; ring

/-- The Hoeffding parameter optimized for the horizon cap and the physical excursion threshold. -/
def tilt (Y B L M : ℝ) : ℝ := 4 * L / (Y * B ^ 2 * M)

theorem tilt_pos {Y B L M : ℝ} (hY : 0 < Y) (hB : 0 < B) (hL : 0 < L) (hM : 0 < M) :
    0 < tilt Y B L M := by unfold tilt; positivity

/-- The scalar bound for each signed excursion with clipping width `B * L`
and threshold `M * L²`. -/
theorem optimized_exponential_le {Y B L M : ℝ} {N : ℕ} (hY : 0 < Y) (hB : 0 < B)
    (hL : 0 ≤ L) (hM : 0 < M) (hN : (N : ℝ) * (L / M ^ 2) ≤ Y) :
    let θ := tilt Y B L M
    Real.exp ((N : ℝ) * (((B * L / 2) ^ 2 * θ ^ 2) / 2) - θ * (M * L ^ 2)) ≤
      Real.exp (-(2 / (Y * B ^ 2)) * L ^ 3) := by
  dsimp only [tilt]
  have hfactor : (N : ℝ) * (((B * L / 2) ^ 2 * (4 * L / (Y * B ^ 2 * M)) ^ 2) / 2) =
      ((N : ℝ) * (L / M ^ 2)) * (2 * L ^ 3 / (Y ^ 2 * B ^ 2)) := by
    field_simp [hY.ne', hB.ne', hM.ne']
    ring
  have hquad : (N : ℝ) * (((B * L / 2) ^ 2 * (4 * L / (Y * B ^ 2 * M)) ^ 2) / 2) ≤
      Y * (2 * L ^ 3 / (Y ^ 2 * B ^ 2)) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ Y * (2 * L ^ 3 / (Y ^ 2 * B ^ 2)) - 4 * L / (Y * B ^ 2 * M) * (M * L ^ 2) :=
      sub_le_sub_right hquad _
    _ = _ := by field_simp [hY.ne', hB.ne', hM.ne']; ring

end QG.Scalar.Microscopic.MainMassAsymptotic
