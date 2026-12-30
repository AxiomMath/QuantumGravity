import QG.Scalar.Laboratory.Communication.Controllers.CostPrice
import QG.Scalar.Laboratory.Communication.Controllers.PriceGraph

/-! Interpolate a rapid Hilbert error with a polynomial higher-order
price on the same physical residual columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral
open private QG.Scalar.Measurements.Laboratory.priceDensity
  QG.Scalar.Measurements.Laboratory.priceDensity_measurable from QG.Scalar.Laboratory.Communication.Controllers.CostPrice
open private QG.Scalar.Measurements.Laboratory.jointLaw_lintegral from QG.Scalar.Laboratory.Communication.Controllers.PriceGraph

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem interpolate_priceFactor {m q : ℕ} (hm : m ≤ q) {s r : ℝ}
    (hs : 1 ≤ s) (hr : 0 < r) :
    s^(2*m) ≤ 1/r + r*s^(2*(2*q)) := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hy : 0 ≤ s^(2*q) := pow_nonneg hs₀ _
  refine (pow_le_pow_right₀ hs (Nat.mul_le_mul_left 2 hm)).trans ?_
  rw [show s^(2*(2*q)) = (s^(2*q))^2 by
    rw [← pow_mul]
    congr 1
    omega]
  by_cases h : s^(2*q) ≤ 1/r
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h' : 1 ≤ r * s^(2*q) := by
      simpa only [mul_comm] using (div_le_iff₀ hr).mp (le_of_not_ge h)
    calc
      _ ≤ (r * s^(2*q)) * s^(2*q) := le_mul_of_one_le_left hy h'
      _ = r * (s^(2*q))^2 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem priceSq_interpolate_column (v : x.H.E) {m q : ℕ} (hm : m ≤ q)
    {r : ℝ} (hr : 0 < r) :
    priceSq x m v ≤ ENNReal.ofReal (1/r) * ENNReal.ofReal (‖v‖^2) +
      ENNReal.ofReal r * priceSq x (2*q) v := by
  rw [← QG.Scalar.Laboratory.labPriceSq_zero x v]
  change (∑' n, ∫⁻ k : Shell n, QG.Scalar.Measurements.Laboratory.priceDensity x m v k) ≤
    ENNReal.ofReal (1/r) * (∑' n, ∫⁻ k : Shell n, QG.Scalar.Measurements.Laboratory.priceDensity x 0 v k) +
    ENNReal.ofReal r * (∑' n, ∫⁻ k : Shell n, QG.Scalar.Measurements.Laboratory.priceDensity x (2*q) v k)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' ((QG.Scalar.Measurements.Laboratory.priceDensity_measurable 0 n v).const_mul _)]
  apply lintegral_mono
  intro k
  have hE : 0 ≤ (freeTotal c.hbar k).1 := (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  have hM : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let s := 1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass
  let a := ∑ i, ‖x.F.wave n v k i‖^2
  have hs : 1 ≤ s := by
    dsimp only [s]
    linarith [Nat.cast_nonneg (α := ℝ) n, div_nonneg hE hM.le]
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ 1 / r := by positivity
  change ENNReal.ofReal (s^(2*m) * a) ≤
    ENNReal.ofReal (1/r) * ENNReal.ofReal (s^(2*0) * a) +
    ENNReal.ofReal r * ENNReal.ofReal (s^(2*(2*q)) * a)
  simp only [Nat.mul_zero, pow_zero, one_mul]
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_add (mul_nonneg h₁ ha) (mul_nonneg hr.le (mul_nonneg (by positivity) ha))]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (interpolate_priceFactor hm hs hr) ha

/-- Trade a square Hilbert error for a higher square price on the same
columns, with one positive parameter for every order at most q. -/
theorem priceSq_interpolate (v : ℕ → x.H.E) {m q : ℕ} (hm : m ≤ q)
    {r : ℝ} (hr : 0 < r) :
    (∑' i, priceSq x m (v i)) ≤ ENNReal.ofReal (1/r) * (∑' i, ENNReal.ofReal (‖v i‖^2)) +
      ENNReal.ofReal r * (∑' i, priceSq x (2*q) (v i)) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun i => priceSq_interpolate_column (v i) hm hr

/-- The same fixed polynomial and Hilbert bounds buy the required
residual price at all integer orders up to q. -/
theorem priceSq_le_of_rapid_mass {j q D : ℕ} (hj : 2 ≤ j) (v : ℕ → x.H.E)
    (hHigh : (∑' i, priceSq x (2*q) (v i)) ≤ ENNReal.ofReal ((j : ℝ)^D))
    (hMass : (∑' i, ENNReal.ofReal (‖v i‖^2)) ≤
      ENNReal.ofReal ((j : ℝ)^(-2*(D : ℤ)-6*(q : ℤ)-4))) :
    ∀ m ≤ q, (∑' i, priceSq x m (v i)) ≤ ENNReal.ofReal ((j : ℝ)^(-2*(q : ℤ))) := by
  let J := (j : ℝ)
  let r := J^(-(D : ℤ)-2*(q : ℤ)-1)
  have hJ₂ : 2 ≤ J := by dsimp only [J]; exact_mod_cast hj
  have hJ₁ : 1 ≤ J := by linarith
  have hJ : 0 < J := by linarith
  have hr : 0 < r := zpow_pos hJ _
  have hLow : 1/r * J^(-2*(D : ℤ)-6*(q : ℤ)-4) ≤ J^(-2*(q : ℤ)-1) := by
    dsimp only [r]
    rw [one_div, ← zpow_neg, ← zpow_add₀ hJ.ne']
    exact zpow_le_zpow_right₀ hJ₁ (by omega)
  have hUp : r * J^D = J^(-2*(q : ℤ)-1) := by
    rw [← zpow_natCast, show r = J^(-(D : ℤ)-2*(q : ℤ)-1) from rfl, ← zpow_add₀ hJ.ne']
    congr 1
    omega
  have hFinal : J^(-2*(q : ℤ)-1) + J^(-2*(q : ℤ)-1) ≤ J^(-2*(q : ℤ)) := by
    calc
      _ = 2 * J^(-2*(q : ℤ)-1) := by ring
      _ ≤ J * J^(-2*(q : ℤ)-1) := mul_le_mul_of_nonneg_right hJ₂ (zpow_nonneg hJ.le _)
      _ = _ := calc
        _ = J^(1 : ℤ) * J^(-2*(q : ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ hJ.ne']; congr 1; omega
  intro m hm
  refine (priceSq_interpolate v hm hr).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hMass) (mul_le_mul' le_rfl hHigh)).trans ?_
  have h₁ : 0 ≤ 1/r := by positivity
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((add_le_add hLow hUp.le).trans hFinal)

/-- The original high columns and the original projection leakage pay
costThrough once the same signed physical residual has the two price
interpolation bounds. -/
theorem costThrough_of_rapid_mass {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j q D : ℕ} {ε a : ℝ} (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    {v b : ℕ → x.H.E} {u : ℕ → Forty → x.H.E}
    (hHighColumn : ∀ i, highColumn U.labels (u i) (b i))
    (hLeak : ∀ i, ‖U.P (b i) - b i‖ ≤ (physicalS j)^(-2 : ℤ))
    (hLeakSum : (∑' i, ENNReal.ofReal (‖U.P (b i) - b i‖^2)) ≤
      ENNReal.ofReal ((physicalS j)^(-4 : ℤ))) :
    let e (i : ℕ) := x.J.symm (v i) - cis (-baseMass j*(a+physicalS j)) • U.P (b i)
    (∑' i, priceSq x (2*q) (e i)) ≤ ENNReal.ofReal ((j : ℝ)^D) →
    (∑' i, ENNReal.ofReal (‖e i‖^2)) ≤ ENNReal.ofReal ((j : ℝ)^(-2*(D : ℤ)-6*(q : ℤ)-4)) →
    Canonical.Timing.costThrough U q a v u := by
  intro e hPrice hMass
  exact ⟨b, hHighColumn, hLeak, hLeakSum, priceSq_le_of_rapid_mass hj e hPrice hMass⟩

/-- The ordinary joint graph on the same free column pays the
dimensionless price, with the inverse mass rescaling. -/
theorem priceSq_le_of_jointGraph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {m : ℕ} {v y : x.H.E} (hy : Graph ((S.jointEnergy c.hbar 1).power m) v y) :
    priceSq x m v ≤ ENNReal.ofReal (((max 1 c.mass⁻¹)^m)^2) * ENNReal.ofReal (‖y‖^2) := by
  let E := S.jointEnergy c.hbar 1
  let K := max 1 c.mass⁻¹
  let w (e : ℝ) := (1 + e)^(2*m)
  have hK : 1 ≤ K := le_max_left _ _
  have hM : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hMeas : Measurable w := by unfold w; fun_prop
  have hE : E.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hNonneg : 0 ≤ᵐ[E.law v] w :=
    (positiveAE hE v).mono fun e he => pow_nonneg (by linarith) _
  have hExp : 2 * (m : ℝ) = ((2*m : ℕ) : ℝ) := by norm_num
  have hInt : Integrable w (E.law v) := by
    have h := (powerMoment hE m v).mp hy.1
    simpa only [hExp, Real.rpow_natCast] using h
  have hNorm : ENNReal.ofReal (‖y‖^2) = ∫⁻ e, ENNReal.ofReal (w e) ∂E.law v := by
    rw [powerNorm hE hy, hExp]
    simpa only [Real.rpow_natCast] using ofReal_integral_eq_lintegral_ofReal hInt hNonneg
  rw [hNorm, QG.Scalar.Measurements.Laboratory.jointLaw_lintegral S c.hbar v hMeas.ennreal_ofReal,
    priceSq, hF, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro k
  let e := (freeTotal c.hbar k).1
  let a := ∑ i, ‖S.wave n v k i‖^2
  have he : 0 ≤ e := (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  have hDiv : e / c.mass ≤ K * e := by
    rw [div_eq_mul_inv, mul_comm e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) he
  have hScale : 1 + (n : ℝ) + e / c.mass ≤ K * (1 + (shellEnergy c.hbar 1).value n k) := by
    rw [shellEnergy_value]
    calc
      _ ≤ K * (1 + (n : ℝ)) + K * e :=
        add_le_add (le_mul_of_one_le_left (by positivity) hK) hDiv
      _ = _ := by unfold e; ring
  have hWeight : (1 + (n : ℝ) + e / c.mass)^(2*m) ≤
      (K^m)^2 * w ((shellEnergy c.hbar 1).value n k) := by
    have hn : 0 ≤ 1 + (n : ℝ) + e / c.mass := by positivity
    have h := pow_le_pow_left₀ hn hScale (2*m)
    simpa only [w, mul_pow, ← pow_mul, Nat.mul_comm m 2] using h
  have hW : 0 ≤ w ((shellEnergy c.hbar 1).value n k) := by
    dsimp only [w]
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  change ENNReal.ofReal ((1 + (n : ℝ) + e / c.mass)^(2*m) * a) ≤
    ENNReal.ofReal ((K^m)^2) * (ENNReal.ofReal (w ((shellEnergy c.hbar 1).value n k)) * ENNReal.ofReal a)
  rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul (sq_nonneg (K^m)), ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWeight (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Sum the inverse graph estimate over the original physical columns
read in the free frame. -/
theorem priceSq_sum_le_of_jointGraphs (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {m : ℕ} {v y : ℕ → x.H.E}
    (hy : ∀ i, Graph ((S.jointEnergy c.hbar 1).power m) (x.J.symm (v i)) (y i)) :
    (∑' i, priceSq x m (x.J.symm (v i))) ≤
      ENNReal.ofReal (((max 1 c.mass⁻¹)^m)^2) * (∑' i, ENNReal.ofReal (‖y i‖^2)) := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => priceSq_le_of_jointGraph S hF (hy i)

/-- Subtract the actual projected high columns with the prescribed
phase, using their Hilbert mass and exact multiplier support. -/
theorem residual_priceSq_le {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j m : ℕ} {ε a : ℝ} (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    (v b : ℕ → x.H.E) :
    (∑' i, priceSq x m
      (x.J.symm (v i) - cis (-baseMass j*(a+physicalS j)) • U.P (b i))) ≤
      2 * ((∑' i, priceSq x m (x.J.symm (v i))) +
        ENNReal.ofReal ((labelPriceScale j ^ m)^2) * (∑' i, ENNReal.ofReal (‖U.P (b i)‖^2))) := by
  let φ := cis (-baseMass j*(a+physicalS j))
  let z (i : ℕ) := φ • U.P (b i)
  have hz (i : ℕ) : U.labels.U (z i) = z i := by
    change U.labels.U (φ • U.P (b i)) = _
    rw [map_smul, (Canonical.Timing.onBand U (b i)).1]
  have hNorm (i : ℕ) : ‖z i‖ = ‖U.P (b i)‖ := by
    change ‖φ • U.P (b i)‖ = _
    rw [norm_smul, show ‖φ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  calc
    _ ≤ ∑' i, 2 * (priceSq x m (x.J.symm (v i)) + priceSq x m (z i)) :=
      ENNReal.tsum_le_tsum fun i => priceSq_sub_le x m _ _
    _ = 2 * ((∑' i, priceSq x m (x.J.symm (v i))) + (∑' i, priceSq x m (z i))) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl (add_le_add le_rfl _)
      exact ENNReal.tsum_le_tsum fun i => by
        rw [← hNorm i]
        exact priceSq_le_of_label_fixed U.labels hj m (hz i)

private theorem labelPriceScale_le_pow {j : ℕ} (hj : 2 ≤ j) :
    labelPriceScale j ≤ (j : ℝ)^15 := by
  let J := (j : ℝ)
  have hJ₂ : 2 ≤ J := by dsimp only [J]; exact_mod_cast hj
  have hJ₁ : 1 ≤ J := by linarith
  have hJ₀ : 0 ≤ J := by linarith
  change 1 + (J^2 + 40) * (140 * (J+2) + 2) ≤ J^15
  have ha : J^2 + 40 ≤ 11 * J^2 := by
    nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hJ₂ 2]
  have hb : 140 * (J + 2) + 2 ≤ 281 * J := by linarith
  calc
    _ ≤ 1 + (11 * J^2) * (281 * J) := by gcongr
    _ ≤ 3092 * J^3 := by nlinarith [one_le_pow₀ hJ₁ (n := 3)]
    _ ≤ J^12 * J^3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hJ₀ _)
      exact (show (3092 : ℝ) ≤ 2^12 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hJ₂ 12)
    _ = _ := by rw [← pow_add]

/-- The fixed inverse-mass conversion is absorbed by one power of the
scale on a common tail, independently of dates and columns. -/
theorem eventually_inverse_mass_fits (c : Constants) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ((max 1 c.mass⁻¹)^m)^2 ≤ (j : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (((max 1 c.mass⁻¹)^m)^2)
  filter_upwards [eventually_ge_atTop j₀] with j hj
  exact hj₀.trans (Nat.cast_le.mpr hj)

/-- Polynomial growth of the phase-corrected residual price. Order
m = 2q supplies the higher price in the interpolation step. -/
theorem residual_priceSq_polynomial {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j m Dv Db : ℕ} {ε a : ℝ} (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j)
    (hUnits : ((max 1 c.mass⁻¹)^m)^2 ≤ (j : ℝ))
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {v b y : ℕ → x.H.E}
    (hy : ∀ i, Graph ((S.jointEnergy c.hbar 1).power m) (x.J.symm (v i)) (y i))
    (hGraphMass : (∑' i, ENNReal.ofReal (‖y i‖^2)) ≤ ENNReal.ofReal ((j : ℝ)^Dv))
    (hProjMass : (∑' i, ENNReal.ofReal (‖U.P (b i)‖^2)) ≤ ENNReal.ofReal ((j : ℝ)^Db)) :
    (∑' i, priceSq x m
      (x.J.symm (v i) - cis (-baseMass j*(a+physicalS j)) • U.P (b i))) ≤
      ENNReal.ofReal ((j : ℝ)^(max (Dv+1) (30*m+Db)+2)) := by
  let J := (j : ℝ)
  let D := max (Dv+1) (30*m+Db)
  have hJ₂ : 2 ≤ J := by dsimp only [J]; exact_mod_cast hj
  have hJ₁ : 1 ≤ J := by linarith
  have hJ₀ : 0 ≤ J := by linarith
  have hTrue : (∑' i, priceSq x m (x.J.symm (v i))) ≤ ENNReal.ofReal (J^D) := by
    refine (priceSq_sum_le_of_jointGraphs S hF hy).trans ?_
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hUnits) hGraphMass).trans ?_
    rw [← ENNReal.ofReal_mul hJ₀, mul_comm, ← pow_succ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hJ₁ (le_max_left _ _))
  have hScale : (labelPriceScale j ^ m)^2 ≤ J^(30*m) := by
    have hL : 0 ≤ labelPriceScale j := by unfold labelPriceScale; positivity
    rw [← pow_mul]
    refine (pow_le_pow_left₀ hL (labelPriceScale_le_pow hj) _).trans_eq ?_
    rw [← pow_mul]
    congr 1
    omega
  have hProjected :
      ENNReal.ofReal ((labelPriceScale j ^ m)^2) * (∑' i, ENNReal.ofReal (‖U.P (b i)‖^2)) ≤
        ENNReal.ofReal (J^D) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) hProjMass).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hJ₀ _), ← pow_add]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hJ₁ (le_max_right _ _))
  refine (residual_priceSq_le (a := a) U hj v b).trans
    ((mul_le_mul' le_rfl (add_le_add hTrue hProjected)).trans ?_)
  change 2 * (ENNReal.ofReal (J^D) + ENNReal.ofReal (J^D)) ≤ ENNReal.ofReal (J^(D+2))
  rw [← ENNReal.ofReal_add (pow_nonneg hJ₀ _) (pow_nonneg hJ₀ _),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = J^D * 4 := by ring
    _ ≤ J^D * J^2 := mul_le_mul_of_nonneg_left
      (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by norm_num) hJ₂ 2)
      (pow_nonneg hJ₀ _)
    _ = _ := (pow_add _ _ _).symm

end QG.Scalar.Measurements.Laboratory
