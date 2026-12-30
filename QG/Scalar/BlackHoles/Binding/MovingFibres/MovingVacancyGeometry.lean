import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

/-! Prices and recoil domains for the old and late copies and the actual defect
window in the moving assignment. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges
open scoped ENNReal

namespace QG.Scalar.Binding.MovingVacancyGeometry

variable {b : Radius}

/-- The calibrated reference price used in `LateRanges.OldImage.price`. -/
def defectReference (p : Body.Calibration b) (j : ℕ) : ℝ :=
  (Body.kappa p true)^(-8/3:ℝ) * (r j)^(5/3:ℝ) / 25

/-- The ordinary-energy strip for every depth at the old index. -/
def oldStrip (p : Body.Calibration b) (j : ℕ) : ℕ := ⌈defectReference p j⌉₊

/-- The ordinary-energy strip for every depth at the late-clock index. -/
def lateStrip (j : ℕ) : ℕ := ⌈r j⌉₊

/-- A common open physical-momentum ball for the copy windows at index `j`. -/
def recoilRadius (j : ℕ) : ℝ := r j / 40

private theorem one_le_r (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)

private theorem r_le_pricePower (j : ℕ) : r j ≤ (r j)^(5/3:ℝ) := by
  calc
    _ = (r j)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_r j) (by norm_num)

private theorem hard_kappa_pos (p : Body.Calibration b) : 0 < Body.kappa p true := by
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  simpa only [Body.kappa, ite_true] using mul_pos p.price.1 (Real.rpow_pos_of_pos hχ (3/8:ℝ))

private theorem boseScale_half_le : Body.boseScale (1/2) ≤ Real.pi / 3 := by
  have hπ : 0 ≤ Real.pi := Real.pi_pos.le
  have hbase : Real.pi ^ 3 / 60 ≤ (Real.pi / 3)^4 := by
    calc
      _ = Real.pi^3 * (1/60) := by ring
      _ ≤ Real.pi^3 * (Real.pi / 81) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (pow_nonneg hπ _)
      _ = _ := by ring
  have hraw : 3 * (4 * Real.pi * (1/2:ℝ)^3 / 3) * Real.pi^2 / 30 = Real.pi^3 / 60 := by
    ring
  rw [Body.boseScale, hraw]
  calc
    _ ≤ ((Real.pi / 3)^4)^((1:ℝ)/4) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ Real.pi / 3) 4]
      norm_num

private theorem hard_kappa_le_half (p : Body.Calibration b) :
    Body.kappa p true ≤ 1/2 := by
  have hκsq : p.κ ^ 2 ≤ (1/3:ℝ)^2 := by
    rw [p.price.2, div_le_iff₀ (by positivity : 0 < 3 * Real.pi)]
    calc
      _ ≤ Real.pi / 3 := boseScale_half_le
      _ = _ := by ring
  have hκ : p.κ ≤ 1/3 := by
    nlinarith only [hκsq, p.price.1, sq_nonneg (p.κ - 1/3)]
  have hχ₀ : 0 ≤ p.χ := zero_le_one.trans p.volume.1.1
  have hχ : p.χ ^ (3/8:ℝ) ≤ 3/2 := by
    calc
      _ ≤ (2:ℝ)^(3/8:ℝ) := Real.rpow_le_rpow hχ₀ p.volume.1.2 (by norm_num)
      _ ≤ (2:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = Real.sqrt 2 := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  simp only [Body.kappa, ite_true]
  calc
    _ ≤ (1/3:ℝ) * (3/2:ℝ) := mul_le_mul hκ hχ (Real.rpow_nonneg hχ₀ _) (by norm_num)
    _ = _ := by norm_num

private theorem oldCoefficient_ge (p : Body.Calibration b) :
    (1/4:ℝ) ≤ (Body.kappa p true)^(-8/3:ℝ) / 25 := by
  have hp : (25/4:ℝ) ≤ (2:ℝ)^(8/3:ℝ) := by
    have hcube : ((2:ℝ)^(8/3:ℝ))^3 = 256 := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      norm_num [show (8/3:ℝ) * (3:ℕ) = 8 by norm_num, Real.rpow_natCast]
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
      (by rw [hcube]; norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 25)]
  calc
    _ = (25/4:ℝ) := by ring
    _ ≤ (2:ℝ)^(8/3:ℝ) := hp
    _ = (1/2:ℝ)^(-8/3:ℝ) := by
      rw [show (-8/3:ℝ) = -(8/3:ℝ) by ring, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (hard_kappa_pos p) (hard_kappa_le_half p) (by norm_num)

private theorem defectReference_lower (p : Body.Calibration b) (j : ℕ) :
    (r j)^(5/3:ℝ) / 4 ≤ defectReference p j := by
  unfold defectReference
  calc
    _ = (1/4:ℝ) * (r j)^(5/3:ℝ) := by ring
    _ ≤ ((Body.kappa p true)^(-8/3:ℝ) / 25) * (r j)^(5/3:ℝ) :=
      mul_le_mul_of_nonneg_right (oldCoefficient_ge p)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_r j)) _)
    _ = _ := by ring

/-- Both copy families meet the canonical moving weights with the same constants,
at every scale index and independently of the copy depth. -/
theorem weights (p : Body.Calibration b) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ j,
      lo * (r j)^(5/3:ℝ) ≤ oldStrip p j ∧
      (oldStrip p j : ℝ) + 1 ≤ hi * (r j)^(5/3:ℝ) ∧
      lo * r j ≤ lateStrip j ∧ (lateStrip j : ℝ) + 1 ≤ hi * r j := by
  let A := (Body.kappa p true)^(-8/3:ℝ) / 25
  have hA : (1/4:ℝ) ≤ A := oldCoefficient_ge p
  refine ⟨1/4, max (A+2) 3, by norm_num, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun j => ?_⟩
  have hr := one_le_r j
  have ht := hr.trans (r_le_pricePower j)
  have hRef : defectReference p j = A * (r j)^(5/3:ℝ) := by
    unfold defectReference A
    ring
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ defectReference p j by
    rw [hRef]
    exact mul_nonneg (by linarith only [hA]) (by linarith only [ht]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = (r j)^(5/3:ℝ) / 4 := by ring
      _ ≤ defectReference p j := defectReference_lower p j
      _ ≤ _ := Nat.le_ceil _
  · change (⌈defectReference p j⌉₊ : ℝ) + 1 ≤ _
    calc
      _ ≤ (A + 2) * (r j)^(5/3:ℝ) := by linarith only [hRef, hceil, ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [ht])
  · have h := Nat.le_ceil (r j)
    change (1/4:ℝ) * r j ≤ (⌈r j⌉₊ : ℝ)
    linarith only [h, hr]
  · have h := Nat.ceil_lt_add_one (zero_le_one.trans hr)
    change (⌈r j⌉₊ : ℝ) + 1 ≤ _
    calc
      _ ≤ 3 * r j := by linarith only [h, hr]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hr)

private theorem ceil_window {a d : ℝ} (ha : 0 ≤ a) (hd : d ∈ stripWindow ⌈a⌉₊) :
    d ∈ Ico a (a+2) := by
  exact ⟨(Nat.le_ceil a).trans hd.1, hd.2.trans (by linarith only [Nat.ceil_lt_add_one ha])⟩

theorem oldWindow_price (p : Body.Calibration b) {j : ℕ} {d : ℝ}
    (hd : d ∈ stripWindow (oldStrip p j)) :
    d ∈ Ico (defectReference p j) (defectReference p j + 2) := by
  have h := Real.rpow_nonneg (zero_le_one.trans (one_le_r j)) (5/3:ℝ)
  exact ceil_window ((div_nonneg h (by norm_num)).trans (defectReference_lower p j)) hd

theorem lateWindow_price {j : ℕ} {d : ℝ} (hd : d ∈ stripWindow (lateStrip j)) :
    d ∈ Ico (r j) (r j + 2) :=
  ceil_window (zero_le_one.trans (one_le_r j)) hd

theorem recoilRadius_pos (j : ℕ) : 0 < recoilRadius j :=
  div_pos (zero_lt_one.trans_le (one_le_r j)) (by norm_num)

/-- The closed physical momentum bound fits strictly inside the common open ball. -/
theorem closedMomentum_subset_ball (j : ℕ) :
    {q : Space3 | ‖q‖ ≤ r j / 50} ⊆ Metric.ball (0 : Space3) (recoilRadius j) := by
  intro q hq
  have hnorm : ‖q‖ ≤ r j / 50 := hq
  rw [Metric.mem_ball, dist_zero_right, recoilRadius]
  linarith only [hnorm, one_le_r j]

private theorem window_recoil {I : Set ℝ} (j : ℕ) (h : ∀ d ∈ I, r j / 4 ≤ d) :
    I ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆ vacancyRegion I := by
  rintro ⟨d, q⟩ ⟨hd, hq⟩
  change dist q 0 < recoilRadius j at hq
  rw [dist_zero_right, recoilRadius] at hq
  exact ⟨hd, hq.trans_le (by linarith only [h d hd])⟩

theorem oldRecoil (p : Body.Calibration b) (j : ℕ) :
    stripWindow (oldStrip p j) ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆
      vacancyRegion (stripWindow (oldStrip p j)) :=
  window_recoil j fun _ hd => (div_le_div_of_nonneg_right (r_le_pricePower j) (by norm_num)).trans
    ((defectReference_lower p j).trans (oldWindow_price p hd).1)

theorem lateRecoil (j : ℕ) :
    stripWindow (lateStrip j) ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆
      vacancyRegion (stripWindow (lateStrip j)) :=
  window_recoil j fun _ hd => (by linarith only [one_le_r j] : r j / 4 ≤ r j).trans
    (lateWindow_price hd).1

/-- The canonical windows have Lebesgue measure one, including the closed
real defect window for an arbitrary actual lower-price function. -/
theorem window_volume (p : Body.Calibration b) (lower : ℕ → ℝ) (key : MovingPatch) :
    volume (key.window (oldStrip p) lateStrip lower) = 1 := by
  cases key <;> simp [MovingPatch.window, Real.volume_Ico, Real.volume_Icc, add_sub_cancel_left]

theorem window_bounded (p : Body.Calibration b) (lower : ℕ → ℝ) (key : MovingPatch) :
    Bornology.IsBounded (key.window (oldStrip p) lateStrip lower) := by
  cases key with
  | oldCopy j _ =>
      exact (isCompact_Icc : IsCompact (Icc (oldStrip p j : ℝ) ((oldStrip p j : ℝ) + 1))).isBounded.subset
        Ico_subset_Icc_self
  | lateCopy j _ =>
      exact (isCompact_Icc : IsCompact (Icc (lateStrip j : ℝ) ((lateStrip j : ℝ) + 1))).isBounded.subset
        Ico_subset_Icc_self
  | defect j => exact (isCompact_Icc : IsCompact (Icc (lower j) (lower j + 1))).isBounded

section Defect

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {p : Body.Calibration b} {M : Body.Assignment f p} {Q : ℕ → Op x.H}
variable (O : QG.Canonical.LateRanges.OldImage M Q)

/-- The uncertainty in the lower defect price carries over to the entire
closed defect window with one unit of additional slack, uniformly in `j`. -/
theorem defectWindow_price :
    ∃ C > (0:ℝ), ∀ j d, d ∈ (MovingPatch.defect j).window (oldStrip p) lateStrip O.lower →
      |d - defectReference p j| ≤ C + 1 := by
  obtain ⟨C, hC, hprice⟩ := O.price
  refine ⟨C, hC, fun j d hd => ?_⟩
  change O.lower j ≤ d ∧ d ≤ O.lower j + 1 at hd
  have hp : |O.lower j - defectReference p j| ≤ C := hprice j
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp
  exact abs_le.mpr ⟨by linarith only [hd.1, hlo], by linarith only [hd.2, hhi]⟩

/-- A pointwise lower-price bound suffices for the entire actual closed window. -/
theorem defectRecoil_of (j : ℕ) (h : r j / 4 ≤ O.lower j) :
    let I := (MovingPatch.defect j).window (oldStrip p) lateStrip O.lower
    I ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆ vacancyRegion I :=
  window_recoil j fun _ hd => h.trans hd.1

/-- The actual defect prices meet the recoil lower bound at every index
past one floor, using the uniform additive error from `OldImage.price`. -/
theorem eventually_defect_lower : ∃ J : ℕ, ∀ j ≥ J, r j / 4 ≤ O.lower j := by
  obtain ⟨C, _, hprice⟩ := O.price
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hr.eventually_ge_atTop (max 4 (4*C)))
  refine ⟨J, fun j hj => ?_⟩
  have h4 : 4 ≤ r j := (le_max_left _ _).trans (hJ j hj)
  have hC : 4*C ≤ r j := (le_max_right _ _).trans (hJ j hj)
  have hr₀ : 0 ≤ r j := zero_le_one.trans (one_le_r j)
  have hfactor : 2 ≤ (r j)^(2/3:ℝ) := by
    calc
      _ = (4:ℝ)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
      _ ≤ (r j)^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_r j) (by norm_num)
  have hpow : 2 * r j ≤ (r j)^(5/3:ℝ) := by
    calc
      _ = r j * 2 := mul_comm _ _
      _ ≤ r j * (r j)^(2/3:ℝ) := mul_le_mul_of_nonneg_left hfactor hr₀
      _ = _ := by
        rw [mul_comm, ← Real.rpow_add_one (zero_lt_one.trans_le (one_le_r j)).ne']
        congr 1
        norm_num
  have hdist : |O.lower j - defectReference p j| ≤ C := hprice j
  linarith only [(abs_le.mp hdist).1, defectReference_lower p j, hpow, hC]

/-- The common recoil ball fits the actual closed defect price window at
every index past one floor. -/
theorem eventually_defectRecoil : ∃ J : ℕ, ∀ j ≥ J,
    let I := (MovingPatch.defect j).window (oldStrip p) lateStrip O.lower
    I ×ˢ Metric.ball (0 : Space3) (recoilRadius j) ⊆ vacancyRegion I := by
  obtain ⟨J, hJ⟩ := eventually_defect_lower O
  exact ⟨J, fun j hj => defectRecoil_of O j (hJ j hj)⟩

end Defect

end QG.Scalar.Binding.MovingVacancyGeometry
