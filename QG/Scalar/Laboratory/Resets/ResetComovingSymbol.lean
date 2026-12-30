import QG.Scalar.Laboratory.Resets.ResetPhysicalSymbol

/-! Change of variables in the weighted square of the cut symbol. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Laboratory
open ScalarModel Boson

/-- The physical cubic symbol in comoving momenta, including the
normalization from the three unitary one-particle dilations. -/
def resetComovingSymbol (L : ℝ) (K : Shell 3 → Spins 3 → ℂ) (k : Shell 3)
    (a : Spins 3) : ℂ :=
  (↑(1 / Real.sqrt (L^3)) : ℂ) * K (fun i => L⁻¹ • k i) a

private theorem planeTriple_inv_smul (L : ℝ) (w q : Space3) :
    (fun i => L⁻¹ • planeTriple (w,q) i) = planeTriple (L⁻¹ • w, L⁻¹ • q) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change L⁻¹ • (-w-q) = -(L⁻¹ • w) - L⁻¹ • q
    rw [smul_sub, smul_neg]

/-- Exact cancellation of the outgoing Lebesgue Jacobian against the
squared cubic normalization. This retains the comoving energy weight
and uses the entire outgoing momentum plane. -/
theorem resetComovingSymbol_outgoing_eq {L : ℝ} (hL : 0 < L)
    (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (w : Space3) (m : ℕ) :
    let f (q : Space3) := ‖K (planeTriple (L⁻¹ • w,q)) a‖ ^ 2 *
      (1 + L * ‖q‖ + L * ‖-(L⁻¹ • w)-q‖) ^ (2*m)
    let g (q : Space3) := ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2 *
      (1 + ‖q‖ + ‖-w-q‖) ^ (2*m)
    (Integrable g ↔ Integrable f) ∧ (∫ q, g q) = ∫ q, f q := by
  dsimp only
  let f (q : Space3) := ‖K (planeTriple (L⁻¹ • w,q)) a‖ ^ 2 *
    (1 + L * ‖q‖ + L * ‖-(L⁻¹ • w)-q‖) ^ (2*m)
  let g (q : Space3) := ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2 *
    (1 + ‖q‖ + ‖-w-q‖) ^ (2*m)
  have hnorm (q : Space3) : L * ‖L⁻¹ • q‖ = ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), ← mul_assoc, mul_inv_cancel₀ hL.ne',
      one_mul]
  have he (q : Space3) : g q = (L ^ 3)⁻¹ * f (L⁻¹ • q) := by
    have hcoord : -(L⁻¹ • w) - L⁻¹ • q = L⁻¹ • (-w-q) := by rw [smul_sub, smul_neg]
    dsimp only [g, f, resetComovingSymbol]
    rw [planeTriple_inv_smul, hcoord, hnorm, hnorm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity),
      mul_assoc]
  change (Integrable g ↔ Integrable f) ∧ (∫ q, g q) = ∫ q, f q
  rw [funext he]
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 hL.ne')))
      (fun q => f (L⁻¹ • q))).trans
      (integrable_comp_smul_iff volume f (inv_ne_zero hL.ne'))
  · rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hL.le,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]

/-- The comoving square integral with all outgoing weights, for a fixed
nonzero comoving momentum. There is no remaining volume factor from
rescaling the two unconstrained legs. -/
theorem resetComovingSymbol_outgoingWeighted (cut : ShearCut) {C L : ℝ}
    (hL : 0 < L) {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3}
    (hm : Measurable fun k => K k a)
    (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {w : Space3} (hw : w ≠ 0) (m : ℕ) :
    let r := ‖w‖ / L
    let ell := Real.sqrt (Real.log (2 + 2 / r))
    let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
    let g (q : Space3) := ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2 *
      (1 + ‖q‖ + ‖-w-q‖) ^ (2*m)
    Integrable g ∧
      (∫ q, g q) ≤ C ^ 2 * (576 * V * r ^ 2 * ell ^ 6 * (1 + 4 * L * r * ell) ^ (2*m)) := by
  have hw' : L⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hL.ne') hw
  have h := resetPhysicalSymbol_outgoingWeighted cut hL.le hm hK hw' m
  have he := resetComovingSymbol_outgoing_eq hL K a w m
  dsimp only at h he ⊢
  have hr : ‖L⁻¹ • w‖ = ‖w‖ / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), div_eq_mul_inv, mul_comm]
  exact ⟨he.1.mpr h.1, he.2.trans_le (by simpa only [hr] using h.2)⟩

open private scale_log_weight from QG.Scalar.Laboratory.Resets.ResetShellWeight

private theorem resetLog_cube {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    a ^ 2 * (Real.log (2 + 2 * L / a)) ^ 3 ≤
      32 * (1 + a ^ 2) * (1 + Real.log (2 + 2 * L)) ^ 3 := by
  let H := Real.log (2 + 2 * L)
  have hH : 0 ≤ H := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log (2 + 2 * L / a) := Real.log_nonneg (by
    have := div_nonneg (show 0 ≤ 2 * L by positivity) ha.le
    linarith)
  have hH3 : H ^ 3 ≤ (1 + H) ^ 3 := pow_le_pow_left₀ hH (by linarith) 3
  have hOne : (1 : ℝ) ≤ (1 + H) ^ 3 :=
    one_le_pow₀ (by linarith)
  by_cases hlt : a < 1
  · have hD : 2 + 2 * L / a ≤ (2 + 2 * L) * (1 / a) := by
      rw [mul_one_div, le_div_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
      linarith
    have hm := Real.log_le_log (by positivity : 0 < 2 + 2 * L / a) hD
    rw [Real.log_mul (by positivity : (2 + 2 * L : ℝ) ≠ 0) (by positivity : (1 / a : ℝ) ≠ 0)] at hm
    let J := Real.log (1 / a)
    have hJ : 0 ≤ J := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
    let y := Real.sqrt (1 / a)
    have hy : 1 ≤ y := by
      change 1 ≤ Real.sqrt (1 / a)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        ((le_div_iff₀ ha).mpr (by linarith) : (1 : ℝ) ≤ 1 / a)
    have hyS : y ^ 2 = 1 / a := Real.sq_sqrt (by positivity)
    have hyM : a * y ^ 2 = 1 := by rw [hyS]; field_simp
    have hyA : a * y ≤ 1 := by
      rw [← hyM]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by decide : 2 ≠ 0)) ha.le
    have hJY : J ≤ 2*y := by
      change Real.log (1 / a) ≤ 2*y
      rw [← hyS, Real.log_pow]
      norm_num
      have hb := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
      linarith
    have htail : a ^ 2 * J ^ 3 ≤ 8 := by
      calc
        _ ≤ a ^ 2 * (2*y) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hJ hJY 3) (sq_nonneg a)
        _ = 8 * ((a*y) * (a*y^2)) := by ring
        _ ≤ _ := by rw [hyM, mul_one]; linarith
    have hsum : (H + J)^3 ≤ 4 * (H^3 + J^3) := by
      linarith only [show 0 ≤ (H-J)^2 * (H+J) by positivity]
    calc
      _ ≤ a ^ 2 * (H+J)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hm 3) (sq_nonneg a)
      _ ≤ a ^ 2 * (4 * (H^3 + J^3)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg a)
      _ ≤ 32 * (1+a^2) * (1+H)^3 := by
        have hA := mul_le_mul_of_nonneg_left hH3 (sq_nonneg a)
        have hB : 0 ≤ a^2 * (1+H)^3 := by positivity
        linarith only [htail, hOne, hA, hB]
  · have hm : Real.log (2 + 2 * L / a) ≤ H := by
      have hd := div_le_self (show 0 ≤ 2 * L by positivity) (le_of_not_gt hlt)
      exact Real.log_le_log (by positivity) (by linarith)
    calc
      _ ≤ a^2 * H^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog hm 3) (sq_nonneg a)
      _ ≤ a^2 * (1+H)^3 := mul_le_mul_of_nonneg_left hH3 (sq_nonneg a)
      _ ≤ _ := by
        gcongr
        linarith only [sq_nonneg a]

/-- Uniform comoving outgoing-leg bound over the entire incoming ray.
The squared cost uses one inverse scale squared, a logarithmic power,
and exactly the polynomial incoming weight of degree `2*m+2`. -/
theorem resetComovingSymbol_outgoingPolynomial (cut : ShearCut) {C L : ℝ}
    (hL : 0 < L) {K : Shell 3 → Spins 3 → ℂ} {a : Spins 3}
    (hm : Measurable fun k => K k a)
    (hK : ∀ k, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {w : Space3} (hw : w ≠ 0) (m : ℕ) :
    let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
    let g (q : Space3) := ‖resetComovingSymbol L K (planeTriple (w,q)) a‖ ^ 2 *
      (1 + ‖q‖ + ‖-w-q‖) ^ (2*m)
    Integrable g ∧ (∫ q, g q) ≤
      (18432 * V * C^2 * 25^m / L^2) *
        (1 + Real.log (2 + 2 * L))^(m+3) * (1 + ‖w‖^2)^(m+1) := by
  let p := ‖w‖
  let H := 1 + Real.log (2 + 2 * L)
  let Z := Real.log (2 + 2 * L / p)
  let ell := Real.sqrt Z
  let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
  have hp : 0 < p := norm_pos_iff.mpr hw
  have hZ : 0 ≤ Z := Real.log_nonneg (by
    have := div_nonneg (show 0 ≤ 2 * L by positivity) hp.le
    linarith)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hs : ell ^ 2 = Z := Real.sq_sqrt hZ
  obtain ⟨hi,hb⟩ := resetComovingSymbol_outgoingWeighted cut hL hm hK hw m
  dsimp only at hi hb ⊢
  have hquot : 2 / (p / L) = 2 * L / p := by field_simp
  have hmul : L * (p / L) = p := by field_simp
  change (∫ q, _) ≤ C ^ 2 * (576 * V * (p / L) ^ 2 *
    (Real.sqrt (Real.log (2 + 2 / (p / L)))) ^ 6 *
    (1 + 4 * L * (p / L) * Real.sqrt (Real.log (2 + 2 / (p / L)))) ^ (2*m)) at hb
  rw [hquot, mul_assoc 4 L, hmul] at hb
  have hW : (p * ell)^2 ≤ (1 + p^2) * H := by
    rw [mul_pow, hs]
    calc
      _ ≤ p^2 * Real.log (2 + 2 * L) + 1 := scale_log_weight hp hL
      _ ≤ _ := by dsimp [H]; nlinarith [sq_nonneg p, Real.log_nonneg (by linarith : 1 ≤ 2 + 2*L)]
  have hU : 1 ≤ (1+p^2)*H := by
    calc
      1 ≤ 1+p^2 := le_add_of_nonneg_right (sq_nonneg p)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hH
  have hx : p*ell ≤ Real.sqrt ((1+p^2)*H) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact hW
  have hx₀ : 1 ≤ Real.sqrt ((1+p^2)*H) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hU
  have hwgt : (1 + 4*p*ell) ^ (2*m) ≤ 25^m * (1+p^2)^m * H^m := by
    rw [show 4*p*ell = 4*(p*ell) by ring]
    calc
      _ ≤ (5 * Real.sqrt ((1+p^2)*H)) ^ (2*m) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by
        rw [pow_mul, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (1+p^2)*H)]
        simp only [mul_pow]
        norm_num
        ring
  have hlead : (p/L)^2 * ell^6 ≤ (32 / L^2) * (1+p^2) * H^3 := by
    rw [show ell^6 = Z^3 by rw [show (6 : ℕ) = 2*3 by decide, pow_mul, hs]]
    calc
      _ = (p^2 * Z^3) / L^2 := by field_simp
      _ ≤ (32*(1+p^2)*H^3) / L^2 :=
        div_le_div_of_nonneg_right (resetLog_cube hp hL) (sq_nonneg L)
      _ = _ := by ring
  refine ⟨hi, hb.trans ?_⟩
  change C^2 * (576 * V * (p/L)^2 * ell^6 * (1+4*p*ell)^(2*m)) ≤
    (18432 * V * C^2 * 25^m / L^2) * H^(m+3) * (1+p^2)^(m+1)
  calc
    _ = (C^2 * 576 * V) * ((p/L)^2 * ell^6) * (1+4*p*ell)^(2*m) := by ring
    _ ≤ (C^2 * 576 * V) * ((32/L^2) * (1+p^2) * H^3) *
        (25^m * (1+p^2)^m * H^m) := by
      have hH₀ : 0 ≤ H := zero_le_one.trans hH
      have he₀ : 0 ≤ ell := Real.sqrt_nonneg _
      gcongr
    _ = _ := by rw [pow_add, pow_add, pow_one]; ring

end QG.Scalar.Laboratory
