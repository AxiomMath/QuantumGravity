import QG.Scalar.Laboratory.Controls.LabFrameColumnComparison
import QG.Scalar.Laboratory.Controls.LabClockFit
import QG.Scalar.Laboratory.Controls.LabDiagonal
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! Fixed-order price bounds on the actual columns from the projected
high-column support and the price of the residual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private QG.Scalar.Laboratory.clock_mass_units from QG.Scalar.Laboratory.Controls.LabClockFit
open private QG.Scalar.Laboratory.controller_subpower from QG.Scalar.Laboratory.Controls.LabDiagonal
open private QG.Scalar.Fields.tubeRatio_subpower_const QG.Scalar.Fields.tubeRatio_subpower_add
  QG.Scalar.Fields.tubeRatio_subpower_mul QG.Scalar.Fields.tubeRatio_subpower_pow
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def priceFactor (c : Constants) (m : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  (1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass)^(2*m)

private def priceDensity (x : Realized c) (m : ℕ) (v : x.H.E) {n : ℕ} (k : Shell n) : ℝ≥0∞ :=
  ENNReal.ofReal (priceFactor c m k * ∑ i, ‖x.F.wave n v k i‖^2)

private theorem priceFactor_nonneg (m : ℕ) {n : ℕ} (k : Shell n) : 0 ≤ priceFactor c m k := by
  have hE : 0 ≤ (freeTotal c.hbar k).1 := (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  unfold priceFactor
  positivity

private theorem priceDensity_measurable (m n : ℕ) (v : x.H.E) :
    AEMeasurable (priceDensity x m v : Shell n → ℝ≥0∞) volume := by
  have hFactor : Measurable (priceFactor c m : Shell n → ℝ) := by
    unfold priceFactor
    rw [show (fun k : Shell n => (1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass)^(2*m)) =
      fun k => (1 + (n : ℝ) + (∑ i, c.hbar * ‖k i‖) / c.mass)^(2*m) by
      funext k
      rw [freeTotal_time]]
    fun_prop
  have hWave := Finset.aemeasurable_sum (Finset.univ : Finset (Spins n)) fun i _ =>
    ((x.F.valid n v).1 i).aemeasurable.norm.pow_const 2
  apply AEMeasurable.ennreal_ofReal
  apply hFactor.aemeasurable.mul
  convert hWave using 1
  funext k
  rw [Finset.sum_apply]

/-- The squared price is subadditive up to the factor two from the
pointwise squared norm inequality, including on the full price domain. -/
theorem priceSq_add_le (x : Realized c) (m : ℕ) (v u : x.H.E) :
    priceSq x m (v + u) ≤ 2 * (priceSq x m v + priceSq x m u) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  change (∑' n, ∫⁻ k : Shell n, priceDensity x m (v+u) k) ≤
    2 * ((∑' n, ∫⁻ k : Shell n, priceDensity x m v k) + ∑' n, ∫⁻ k : Shell n, priceDensity x m u k)
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← lintegral_add_left' (priceDensity_measurable m n v) (priceDensity x m u),
    ← lintegral_const_mul' (2 : ℝ≥0∞) (fun k : Shell n => priceDensity x m v k + priceDensity x m u k)
      (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [S.wave_add n v u] with k hk
  let a := ∑ i, ‖x.F.wave n v k i‖^2
  let b := ∑ i, ‖x.F.wave n u k i‖^2
  let P := priceFactor c m k
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP : 0 ≤ P := priceFactor_nonneg m k
  have hSum : (∑ i, ‖x.F.wave n (v+u) k i‖^2) ≤ 2 * (a + b) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have he : x.F.wave n (v+u) k i = x.F.wave n v k i + x.F.wave n u k i := congrFun hk i
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
    nlinarith only [sq_nonneg (‖x.F.wave n v k i‖ - ‖x.F.wave n u k i‖)]
  change ENNReal.ofReal (P * ∑ i, ‖x.F.wave n (v+u) k i‖^2) ≤
    2 * (ENNReal.ofReal (P * a) + ENNReal.ofReal (P * b))
  rw [← ENNReal.ofReal_add (mul_nonneg hP ha) (mul_nonneg hP hb), ← mul_add,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hSum hP

theorem priceSq_neg (x : Realized c) (m : ℕ) (v : x.H.E) : priceSq x m (-v) = priceSq x m v := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  unfold priceSq
  apply tsum_congr
  intro n
  apply lintegral_congr_ae
  have h := S.wave_smul n (-1 : ℂ) v
  simp only [neg_smul, one_smul] at h
  filter_upwards [h] with k hk
  have he (i : Spins n) : x.F.wave n (-v) k i = -x.F.wave n v k i := congrFun hk i
  simp only [he, norm_neg]

theorem priceSq_sub_le (x : Realized c) (m : ℕ) (v u : x.H.E) :
    priceSq x m (v - u) ≤ 2 * (priceSq x m v + priceSq x m u) := by
  simpa only [sub_eq_add_neg, priceSq_neg] using priceSq_add_le x m v (-u)

/-- A bound on the shifted dimensionless count plus energy on the
whole support of the laboratory label multiplier. -/
def labelPriceScale (j : ℕ) : ℝ :=
  1 + ((j : ℝ)^2 + 40) * (140 * ((j : ℝ) + 2) + 2)

private theorem one_le_labelPriceScale (j : ℕ) : 1 ≤ labelPriceScale j := by
  unfold labelPriceScale
  exact le_add_of_nonneg_right (by positivity)

private theorem multiplier_priceScale {j n : ℕ} (hj : 2 ≤ j) (k : Shell n) (a : Spins n)
    (h : multiplier c j k a) :
    1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass ≤ labelPriceScale j := by
  obtain ⟨b, hb, _, hLow, _, hn, _⟩ := h
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hLength : c.hbar / c.mass = c.length := by
    apply (div_eq_iff hMass.ne').2
    have he := QG.Scalar.Laboratory.clock_mass_units c
    field_simp [c.quantum.ne'] at he
    exact he.symm
  have hEnergy : (freeTotal c.hbar k).1 / c.mass = ∑ i, c.length * ‖k i‖ := by
    rw [freeTotal_time, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_right_comm, hLength]
  have hsqrt₁ : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hCarrier : carrier j ≤ (j : ℝ) + 2 := by
    unfold carrier
    calc
      _ ≤ ((j : ℝ) + Real.sqrt 2)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have hCarrier₀ : 0 ≤ carrier j := by unfold carrier; positivity
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hWidth : (j : ℝ)^(-3:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hj₁ (by norm_num)
  let T := 140 * ((j : ℝ) + 2) + 1
  have hSlot (i : Fin n) : c.length * ‖k i‖ ≤ T := by
    by_cases hi : i ∈ range b
    · obtain ⟨l, rfl⟩ := hi
      have hl : (l.val : ℝ) ≤ 40 := by exact_mod_cast (Nat.le_of_lt l.isLt)
      have hBand : bandSlot j l ≤ 140 * ((j : ℝ) + 2) := by
        unfold bandSlot
        exact mul_le_mul (by linarith) hCarrier hCarrier₀ (by norm_num)
      have hu := (le_abs_self _).trans ((hb l).le.trans hWidth)
      change c.length * ‖k (b l)‖ - bandSlot j l ≤ 1 at hu
      dsimp only [T]
      linarith
    · exact (hLow i hi).le.trans (le_add_of_nonneg_left (by positivity))
  have hTotal : (∑ i, c.length * ‖k i‖) ≤ (n : ℝ) * T := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hSlot i)
  have hnCast : (n : ℝ) ≤ (j : ℝ)^2 + 40 := by exact_mod_cast hn
  rw [hEnergy, labelPriceScale]
  calc
    _ ≤ 1 + (n : ℝ) + (n : ℝ) * T := add_le_add_right hTotal _
    _ = 1 + (n : ℝ) * (T + 1) := by ring
    _ ≤ 1 + ((j : ℝ)^2 + 40) * (140 * ((j : ℝ) + 2) + 2) := by
      rw [show T + 1 = 140 * ((j : ℝ) + 2) + 2 by dsimp [T]; ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hnCast (show 0 ≤ 140 * ((j : ℝ) + 2) + 2 by positivity)) _

/-- The supported column price is bounded by its Hilbert norm and the
uniform mass-rescaled shell multiplier. -/
theorem priceSq_le_of_label_fixed {j : ℕ} (D : Labels x j) (hj : 2 ≤ j)
    (m : ℕ) {v : x.H.E} (hv : D.U v = v) :
    priceSq x m v ≤ ENNReal.ofReal ((labelPriceScale j ^ m)^2) * ENNReal.ofReal (‖v‖^2) := by
  rw [← QG.Scalar.Laboratory.labPriceSq_zero x v, priceSq, priceSq, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hSelect := D.selects n v
  rw [hv] at hSelect
  filter_upwards [hSelect] with k hk
  have hWave : 0 ≤ ∑ a, ‖x.F.wave n v k a‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Nat.mul_zero, pow_zero, one_mul, ← ENNReal.ofReal_mul (sq_nonneg (labelPriceScale j ^ m))]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : ∃ a, multiplier c j k a
  · obtain ⟨a, ha⟩ := h
    have hE : 0 ≤ (freeTotal c.hbar k).1 := (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
    have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
    rw [← pow_mul, Nat.mul_comm m 2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (multiplier_priceScale hj k a ha) _) hWave
  · have hZero (a : Spins n) : x.F.wave n v k a = 0 := by
      simpa only [ite_eq_right (fun ha => h ⟨a, ha⟩)] using hk a
    simp only [hZero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, le_rfl]

/-- A common polynomial norm cap at each fixed price order. -/
def costPricePolynomial (m j : ℕ) : ℝ := 4 * labelPriceScale j ^ m

theorem costPricePolynomial_nonneg (m j : ℕ) : 0 ≤ costPricePolynomial m j :=
  mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans (one_le_labelPriceScale j)) _)

theorem costPricePolynomial_subpower (m : ℕ) :
    subpower atTop physicalS (costPricePolynomial m) 0 := by
  have hj : subpower atTop physicalS (fun j => (j : ℝ)) 0 := by
    exact QG.Scalar.Laboratory.controller_subpower id (fun j => by dsimp only [id]; omega)
  have hBase : subpower atTop physicalS labelPriceScale 0 :=
    QG.Scalar.Fields.tubeRatio_subpower_add (QG.Scalar.Fields.tubeRatio_subpower_const 1)
      (QG.Scalar.Fields.tubeRatio_subpower_mul
        (QG.Scalar.Fields.tubeRatio_subpower_add (QG.Scalar.Fields.tubeRatio_subpower_pow hj 2)
          (QG.Scalar.Fields.tubeRatio_subpower_const 40))
        (QG.Scalar.Fields.tubeRatio_subpower_add
          (QG.Scalar.Fields.tubeRatio_subpower_mul (QG.Scalar.Fields.tubeRatio_subpower_const 140)
            (QG.Scalar.Fields.tubeRatio_subpower_add hj (QG.Scalar.Fields.tubeRatio_subpower_const 2)))
          (QG.Scalar.Fields.tubeRatio_subpower_const 2)))
  exact QG.Scalar.Fields.tubeRatio_subpower_mul (QG.Scalar.Fields.tubeRatio_subpower_const 4)
    (QG.Scalar.Fields.tubeRatio_subpower_pow hBase m)

/-- The residual price and the physical Hilbert mass pay the full
ordinary price on the same columns at every fixed admitted order. -/
theorem costThrough_priceSq_le {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j m q : ℕ} {ε a B : ℝ} (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {v : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hCost : Canonical.Timing.costThrough U q a v u)
    (hMass : (∑' i, ENNReal.ofReal (‖v i‖^2)) ≤ ENNReal.ofReal (B^2)) :
    (∑' i, priceSq x m (x.J.symm (v i))) ≤
      ENNReal.ofReal ((costPricePolynomial m j * max 1 |B|)^2) := by
  obtain ⟨b, _, _, _, hCost⟩ := hCost
  let φ := cis (-baseMass j * (a + physicalS j))
  let z (i : ℕ) := φ • U.P (b i)
  let r (i : ℕ) := x.J.symm (v i) - z i
  let P := labelPriceScale j ^ m
  let M := max 1 |B|
  have hM : 1 ≤ M := le_max_left _ _
  have hM₂ : 1 ≤ M^2 := one_le_pow₀ hM
  have hB : B^2 ≤ M^2 := by
    rw [← sq_abs B]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have hP : 1 ≤ P := one_le_pow₀ (one_le_labelPriceScale j)
  have hP₂ : 1 ≤ P^2 := one_le_pow₀ hP
  have hR (l : ℕ) (hl : l ≤ q) : (∑' i, priceSq x l (r i)) ≤ 1 := by
    refine (hCost l hl).trans ?_
    rw [← ENNReal.ofReal_one]
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hExp : -2 * (q : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Int.natCast_nonneg q)
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ hj₁ hExp)
  have hZ (i : ℕ) : U.labels.U (z i) = z i := by
    have hU : U.labels.U (U.P (b i)) = U.P (b i) :=
      DFunLike.congr_fun U.support.2.2.1 (b i)
    rw [show z i = φ • U.P (b i) from rfl, map_smul, hU]
  have hMass₀ : (∑' i, priceSq x 0 (x.J.symm (v i))) ≤ ENNReal.ofReal (B^2) := by
    simpa only [QG.Scalar.Laboratory.labPriceSq_zero, LinearIsometryEquiv.norm_map] using hMass
  have hZMass : (∑' i, ENNReal.ofReal (‖z i‖^2)) ≤ 2 * (ENNReal.ofReal (B^2) + 1) := by
    calc
      _ ≤ ∑' i, 2 * (priceSq x 0 (x.J.symm (v i)) + priceSq x 0 (r i)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← QG.Scalar.Laboratory.labPriceSq_zero x, show z i = x.J.symm (v i) - r i by simp [r]]
        exact priceSq_sub_le x 0 _ _
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
        exact mul_le_mul' le_rfl (add_le_add hMass₀ (hR 0 (Nat.zero_le q)))
  have hZPrice : (∑' i, priceSq x m (z i)) ≤
      ENNReal.ofReal (P^2) * (2 * (ENNReal.ofReal (B^2) + 1)) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal (P^2) * ENNReal.ofReal (‖z i‖^2) :=
        ENNReal.tsum_le_tsum fun i => priceSq_le_of_label_fixed U.labels hj m (hZ i)
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hZMass
  calc
    _ ≤ ∑' i, 2 * (priceSq x m (r i) + priceSq x m (z i)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      simpa only [r, sub_add_cancel] using priceSq_add_le x m (x.J.symm (v i) - z i) (z i)
    _ ≤ 2 * (1 + ENNReal.ofReal (P^2) * (2 * (ENNReal.ofReal (B^2) + 1))) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      exact mul_le_mul' le_rfl (add_le_add (hR m hm) hZPrice)
    _ = ENNReal.ofReal (2 * (1 + P^2 * (2 * (B^2 + 1)))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_mul (sq_nonneg P),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_add (sq_nonneg B) zero_le_one,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ (4 * P * M)^2
      have hProd : 1 ≤ P^2 * M^2 := one_le_mul_of_one_le_of_one_le hP₂ hM₂
      have hTerm := mul_le_mul_of_nonneg_left (add_le_add hB hM₂) (sq_nonneg P)
      nlinarith only [hProd, hTerm]

end QG.Scalar.Measurements.Laboratory
