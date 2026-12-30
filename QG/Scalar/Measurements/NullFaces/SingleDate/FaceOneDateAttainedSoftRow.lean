import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPrefilter
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSoftPriceCentre

/-! The attained nominal shell fits the physical copy-false row before
adding its marker fibre, with a unit window on the ordinary row price. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Topology

namespace QG.Scalar.Laboratory

open private filling_excludes_other_bands fraction_rpow_dist_one
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSoftPriceCentre

private theorem attainedCentre_pos_bounds {radius : Radius} (p : Body.Calibration radius) :
    ∀ᶠ a : ℝ in atTop, a ≤ oneDatePrefilterScale p a ^ 4 / a ∧
      oneDatePrefilterScale p a ^ 4 / a ≤ a ^ 2 := by
  let κ := p.κ ^ (8 / 3 : ℝ)
  have hκ : 0 < κ := Real.rpow_pos_of_pos p.price.1 _
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually_ge_atTop κ
  have hDecay := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop κ⁻¹
  filter_upwards [hGrow, hDecay, eventually_gt_atTop (0 : ℝ)] with a hGrow hDecay ha
  have hPow : oneDatePrefilterScale p a ^ 4 = a ^ (8 / 3 : ℝ) / κ := by
    rw [(oneDate_prefilterScale_normalization p ha).2.1, Real.div_rpow ha.le p.price.1.le]
  have hLo : a ^ (8 / 3 : ℝ) = a ^ 2 * a ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    norm_num
  have hHi : a ^ (8 / 3 : ℝ) * a ^ (1 / 3 : ℝ) = a ^ 3 := by
    rw [← Real.rpow_add ha, show (8 / 3 : ℝ) + 1 / 3 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  constructor
  · rw [le_div_iff₀ ha, hPow, le_div_iff₀ hκ, hLo, ← pow_two]
    exact mul_le_mul_of_nonneg_left hGrow (sq_nonneg a)
  · rw [div_le_iff₀ ha, hPow, div_le_iff₀ hκ, ← pow_succ]
    calc
      _ = a ^ 3 * (a ^ (1 / 3 : ℝ))⁻¹ := by
        rw [← hHi, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne', mul_one]
      _ ≤ a ^ 3 * κ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
        exact (inv_le_comm₀ (Real.rpow_pos_of_pos ha _) hκ).mpr hDecay

/-- On the original attained shell, all marker momenta in the canonical
ball pass the unmarked copy-false row at sufficiently large nominal
price. The exact ordinary price is within one mass unit of the centre.
At fourth powers this gives the row guards of `Body.sectionWave`. -/
theorem oneDate_attained_soft_row {radius : Radius} (p : Body.Calibration radius)
    {α : ℝ} (hα : α ≤ 1) : ∀ᶠ a : ℝ in atTop,
    ∀ {c : Constants} {n : ℕ} (q : Space3) (k : Shell n) (σ : Spins n),
      (∀ l, frequency c (k l) ∈ Body.filling a) →
      |Body.energy c k - oneDatePrefilterScale p a ^ 4 / a| < a ^ (-1 + α) →
      ‖Body.momentum c k‖ < a ^ (-1 + α) →
      ‖q‖ ≤ a ^ (-7 / 8 : ℝ) →
      Body.row p c a false false q k σ ∧ Body.price p c a false k ∈ Icc (a-1) (a+1) := by
  have hTotal := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop 2
  filter_upwards [attainedCentre_pos_bounds p, hTotal, eventually_ge_atTop (32 : ℝ)] with a hE hTotal ha
  intro c n q k σ hBand hEnergy hP hq
  have ha₀ : 0 < a := by linarith
  have ha₁ : 1 ≤ a := by linarith
  have ha₂ : 2 ≤ a := by linarith
  let E := oneDatePrefilterScale p a ^ 4 / a
  have hE₀ : 0 < E := ha₀.trans_le hE.1
  have hNeg (t : ℝ) (ht : t ≤ 0) : a ^ t ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le ha₁ ht
  have hNear := hEnergy.le.trans (hNeg _ (by linarith))
  have hSep (l : Fin n) := filling_excludes_other_bands ha (hBand l)
  have hLow : Body.bandSum c k (Body.low a) = 0 := by
    simp [Body.bandSum, (hSep _).1]
  have hFill : Body.bandSum c k (Body.filling a) = Body.energy c k := by
    simp [Body.bandSum, Body.energy, hBand]
  have hHard : Body.num c k (Body.hardBand a) = 0 := by
    simp [Body.num, (hSep _).2.1]
  have hMark : Body.num c k {f | Body.secondMarker a f} = 0 := by
    simp [Body.num, (hSep _).2.2]
  have hEK : a * E = oneDatePrefilterScale p a ^ 4 := by dsimp [E]; field_simp
  have href := (oneDate_prefilterScale_normalization p ha₀).2.2
  rw [← hEK] at href
  have hKin : 0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ =>
    (Real.rpow_nonneg ha₀.le _).trans (hBand i).1
  have hPrice : Body.price p c a false k = a * (Body.energy c k / E) ^ (3 / 8 : ℝ) := by
    simp only [Body.price, Bool.false_eq_true, ↓reduceIte, hLow, hFill, zero_add]
    calc
      Body.charge p false (a * Body.energy c k) =
          Body.charge p false ((a * E) * (Body.energy c k / E)) := by
        congr 1
        field_simp [hE₀.ne']
      _ = Body.charge p false (a * E) * (Body.energy c k / E) ^ (3 / 8 : ℝ) := by
        unfold Body.charge
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      _ = _ := by rw [href]
  have hClose : |Body.price p c a false k - a| ≤ 1 := by
    rw [hPrice, ← mul_sub_one, abs_mul, abs_of_pos ha₀]
    calc
      _ ≤ a * |Body.energy c k / E - 1| := mul_le_mul_of_nonneg_left
        (fraction_rpow_dist_one (div_nonneg hKin hE₀.le) (by norm_num) (by norm_num)) ha₀.le
      _ = (a / E) * |Body.energy c k - E| := by
        rw [show Body.energy c k / E - 1 = (Body.energy c k - E) / E by field_simp,
          abs_div, abs_of_pos hE₀]
        ring
      _ ≤ 1 := (mul_le_mul (div_le_one₀ hE₀ |>.mpr hE.1) hNear (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)
  have hNum : (n : ℝ) * a⁻¹ ≤ Body.energy c k := by
    have hEach (l : Fin n) : a⁻¹ ≤ frequency c (k l) := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le ha₁ (by norm_num)).trans (hBand l).1
    simpa only [Body.energy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
  have hMass : (n : ℝ) ≤ a * (2 * a ^ 2) := by
    rw [← div_eq_mul_inv] at hNum
    have hBound := (abs_le.mp hNear).2
    have hASq : 1 ≤ a ^ 2 := one_le_pow₀ ha₁
    exact ((div_le_iff₀ ha₀).mp hNum).trans (by
      rw [mul_comm (Body.energy c k) a]
      exact mul_le_mul_of_nonneg_left (by linarith [hE.2]) ha₀.le)
  have hSize : (n : ℝ) + 3 ≤ a ^ 5 := by
    have h3 : 3 ≤ a ^ 3 := (by norm_num : (3 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) ha₂ _)
    have h4 : 4 ≤ a ^ 2 := (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) ha₂ _)
    calc
      _ ≤ 3 * a ^ 3 := by linarith [show a * (2 * a ^ 2) = 2 * a ^ 3 by ring]
      _ ≤ a ^ 5 := by
        rw [show a ^ 5 = a ^ 2 * a ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hMom : ‖q + Body.momentum c k‖ ≤ a ^ (1 / 16 : ℝ) := by
    exact (norm_add_le _ _).trans ((add_le_add (hq.trans (hNeg _ (by norm_num)))
      (hP.le.trans (hNeg _ (by linarith)))).trans (by convert hTotal using 1; norm_num))
  have hPriceRow : |Body.price p c a false k - a| ≤ 8 * a ^ (3 / 4 : ℝ) := by
    have hAux : 1 ≤ a ^ (3 / 4 : ℝ) := Real.one_le_rpow ha₁ (by norm_num)
    exact hClose.trans (by linarith)
  refine ⟨?_, ⟨by linarith [(abs_le.mp hClose).1], by linarith [(abs_le.mp hClose).2]⟩⟩
  unfold Body.row
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, hLow, hHard, hMark]
  exact ⟨hq, hSize, hMom, hPriceRow, fun l => Or.inr (Or.inl (hBand l)), by simp,
    by simp [Real.rpow_nonneg ha₀.le]⟩

end QG.Scalar.Laboratory
