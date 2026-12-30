import QG.Scalar.Scattering.Collision.Angular.SubleadingReplacement
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Scalar angular convolution powers and the weighted elastic-series remainder. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- The scalar power indexed by the number of integrations, with output first. -/
def subleadingElasticPower (K : Angle → Angle → ℂ) : ℕ → Angle → Angle → ℂ
  | 0 => K
  | j+1 => fun b a => ∫ l, K b l * subleadingElasticPower K j l a ∂phaseTwo

private theorem elasticMul_measurable {K P : Angle → Angle → ℂ}
    (hK : Measurable (uncurry K)) (hP : Measurable (uncurry P)) :
    Measurable (fun z : (Angle × Angle) × Angle => K z.1.1 z.2 * P z.2 z.1.2) :=
  (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hP.comp (measurable_snd.prodMk measurable_fst.snd))

theorem subleadingElasticPower_measurable {K : Angle → Angle → ℂ}
    (hK : Measurable (uncurry K)) :
    ∀ j, Measurable (uncurry (subleadingElasticPower K j)) := by
  intro j
  induction j with
  | zero => exact hK
  | succ j ih => exact (elasticMul_measurable hK ih).stronglyMeasurable.integral_prod_right'.measurable

private theorem elasticBound_nonneg {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) : 0 ≤ B := by
  let a : Angle := ⟨axis 0, by simp [axis]⟩
  exact (norm_nonneg _).trans (hB a a)

theorem subleadingElasticPower_norm_le {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) :
    ∀ j b a, ‖subleadingElasticPower K j b a‖ ≤ B * (phaseTwo.real univ * B)^j := by
  intro j
  induction j with
  | zero => simpa only [subleadingElasticPower, pow_zero, mul_one] using hB
  | succ j ih =>
    intro b a
    rw [subleadingElasticPower]
    have h : ‖∫ l, K b l * subleadingElasticPower K j l a ∂phaseTwo‖ ≤
        (B * (B * (phaseTwo.real univ * B)^j)) * phaseTwo.real univ := by
      apply norm_integral_le_of_norm_le_const
      refine Eventually.of_forall fun l => ?_
      rw [norm_mul]
      exact mul_le_mul (hB b l) (ih l a) (norm_nonneg _) (elasticBound_nonneg hB)
    exact h.trans_eq (by rw [pow_succ]; ring)

private def elasticTerm (K : Angle → Angle → ℂ) (b a : Angle) (j : ℕ) : ℂ :=
  (Complex.I^j / ((j+1).factorial : ℂ)) * subleadingElasticPower K j b a

/-- The scalar elastic angular exponential series with the linear term normalized to K. -/
def subleadingElasticSeries (K : Angle → Angle → ℂ) (b a : Angle) : ℂ :=
  ∑' j : ℕ, elasticTerm K b a j

theorem subleadingElasticSeries_measurable {K : Angle → Angle → ℂ}
    (hK : Measurable (uncurry K)) : Measurable (uncurry (subleadingElasticSeries K)) :=
  Measurable.tsum fun j => measurable_const.mul (subleadingElasticPower_measurable hK j)

private theorem elasticTerm_norm (K : Angle → Angle → ℂ) (b a : Angle) (j : ℕ) :
    ‖elasticTerm K b a j‖ = ‖subleadingElasticPower K j b a‖ / ((j+1).factorial : ℝ) := by
  simp only [elasticTerm, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow,
    Complex.norm_natCast]
  ring

/-- The power-over-factorial bound is independent of both axes. -/
theorem subleadingElasticSeries_term_bound {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) (j : ℕ) (b a : Angle) :
    ‖(Complex.I^j / ((j+1).factorial : ℂ)) * subleadingElasticPower K j b a‖ ≤
      B * ((phaseTwo.real univ * B)^j / j.factorial) := by
  change ‖elasticTerm K b a j‖ ≤ _
  rw [elasticTerm_norm, ← mul_div_assoc]
  have hFact : (j.factorial : ℝ) ≤ ((j+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  have hB₀ := elasticBound_nonneg hB
  have hM : 0 ≤ phaseTwo.real univ * B := mul_nonneg ENNReal.toReal_nonneg hB₀
  exact div_le_div₀ (by positivity) (subleadingElasticPower_norm_le hB j b a)
    (by positivity) hFact

theorem subleadingElasticSeries_majorant_hasSum (B : ℝ) :
    HasSum (fun j : ℕ => B * ((phaseTwo.real univ * B)^j / j.factorial))
      (B * Real.exp (phaseTwo.real univ * B)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (phaseTwo.real univ * B)).mul_left B

theorem subleadingElasticSeries_summable_norm {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) (b a : Angle) :
    Summable (fun j : ℕ =>
      ‖(Complex.I^j / ((j+1).factorial : ℂ)) * subleadingElasticPower K j b a‖) := by
  refine (subleadingElasticSeries_majorant_hasSum B).summable.of_norm_bounded fun j => ?_
  rw [norm_norm]
  exact subleadingElasticSeries_term_bound hB j b a

theorem subleadingElasticSeries_norm_le {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) (b a : Angle) :
    ‖subleadingElasticSeries K b a‖ ≤ B * Real.exp (phaseTwo.real univ * B) :=
  tsum_of_norm_bounded (subleadingElasticSeries_majorant_hasSum B) fun j =>
    subleadingElasticSeries_term_bound hB j b a

private def elasticWeight (b a : Angle) : ℝ := subleadingAngle b a * (1-subleadingAngle b a)

private theorem elasticUnit (a : Angle) : ‖a.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using a.property

private def perpendicular (a : Angle) (x : Space3) : Space3 := x - ⟪x,a.val⟫_ℝ • a.val

private theorem perpendicular_sq (a : Angle) (x : Space3) :
    ‖perpendicular a x‖^2 = ‖x‖^2 - ⟪x,a.val⟫_ℝ^2 := by
  rw [perpendicular, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    elasticUnit]
  simp only [mul_one, sq_abs]
  ring

private theorem perpendicular_norm_le (a : Angle) (x : Space3) :
    ‖perpendicular a x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [perpendicular_sq]
  exact sub_le_self _ (sq_nonneg _)

private theorem elasticWeight_eq (b a : Angle) :
    4 * elasticWeight b a = ‖perpendicular a b.val‖^2 := by
  rw [perpendicular_sq, elasticUnit]
  unfold elasticWeight subleadingAngle
  ring

private theorem elasticWeight_nonneg (b a : Angle) : 0 ≤ elasticWeight b a := by
  linarith only [elasticWeight_eq b a, sq_nonneg ‖perpendicular a b.val‖]

private theorem elasticWeight_triangle (b l a : Angle) :
    elasticWeight b a ≤ 2*(elasticWeight b l + elasticWeight l a) := by
  let c := ⟪b.val,l.val⟫_ℝ
  have hc : |c| ≤ 1 := by
    simpa only [Real.norm_eq_abs, elasticUnit, mul_one, c] using
      norm_inner_le_norm (𝕜 := ℝ) b.val l.val
  have hSplit : perpendicular a b.val = perpendicular a (perpendicular l b.val) +
      c • perpendicular a l.val := by
    dsimp only [perpendicular, c]
    simp only [inner_sub_left, real_inner_smul_left, sub_smul, smul_sub, smul_smul]
    abel
  have hNorm : ‖perpendicular a b.val‖ ≤ ‖perpendicular l b.val‖ + ‖perpendicular a l.val‖ := by
    rw [hSplit]
    refine (norm_add_le _ _).trans (add_le_add (perpendicular_norm_le _ _) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  nlinarith only [hSq, sq_nonneg (‖perpendicular l b.val‖ - ‖perpendicular a l.val‖),
    elasticWeight_eq b a, elasticWeight_eq b l, elasticWeight_eq l a]

private theorem elasticPower_column_integrable {K : Angle → Angle → ℂ} {B : ℝ}
    (hK : Measurable (uncurry K)) (hB : ∀ b a, ‖K b a‖ ≤ B) (j : ℕ) (a : Angle) :
    Integrable (fun b => ‖subleadingElasticPower K j b a‖) phaseTwo := by
  have hm := ((subleadingElasticPower_measurable hK j).comp
    (measurable_id.prodMk measurable_const : Measurable (fun b : Angle => (b,a)))).norm
  exact Integrable.of_bound hm.aestronglyMeasurable _
    (Eventually.of_forall fun b => by rw [norm_norm]; exact subleadingElasticPower_norm_le hB j b a)

private theorem elasticKernel_row_integrable {K : Angle → Angle → ℂ} {B : ℝ}
    (hK : Measurable (uncurry K)) (hB : ∀ b a, ‖K b a‖ ≤ B) (b : Angle) :
    Integrable (fun l => ‖K b l‖) phaseTwo := by
  have hm := (hK.comp
    (measurable_const.prodMk measurable_id : Measurable (fun l : Angle => (b,l)))).norm
  exact Integrable.of_bound hm.aestronglyMeasurable B
    (Eventually.of_forall fun l => by rw [norm_norm]; exact hB b l)

private theorem elasticNormMul_measurable {K : Angle → Angle → ℂ}
    (hK : Measurable (uncurry K)) (j : ℕ) :
    Measurable (fun z : (Angle × Angle) × Angle =>
      ‖K z.1.1 z.2‖ * ‖subleadingElasticPower K j z.2 z.1.2‖) := by
  simpa only [norm_mul] using
    (elasticMul_measurable hK (subleadingElasticPower_measurable hK j)).norm

private theorem elasticNormMul_bound {K : Angle → Angle → ℂ} {B : ℝ}
    (hB : ∀ b a, ‖K b a‖ ≤ B) (j : ℕ) (b l a : Angle) :
    ‖‖K b l‖ * ‖subleadingElasticPower K j l a‖‖ ≤
      B * (B * (phaseTwo.real univ * B)^j) := by
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (hB b l) (subleadingElasticPower_norm_le hB j l a)
    (norm_nonneg _) (elasticBound_nonneg hB)

private theorem elasticPower_column_le {K : Angle → Angle → ℂ} {B L : ℝ}
    (hK : Measurable (uncurry K)) (hB : ∀ b a, ‖K b a‖ ≤ B) (hL : 0 ≤ L)
    (hCol : ∀ a, (∫ b, ‖K b a‖ ∂phaseTwo) ≤ L) :
    ∀ j a, (∫ b, ‖subleadingElasticPower K j b a‖ ∂phaseTwo) ≤ L^(j+1) := by
  intro j
  induction j with
  | zero => simpa only [subleadingElasticPower, Nat.zero_add, pow_one] using hCol
  | succ j ih =>
    intro a
    let Y (l : Angle) := ‖subleadingElasticPower K j l a‖
    let H (b l : Angle) := ‖K b l‖ * Y l
    have hH : Integrable (uncurry H) (phaseTwo.prod phaseTwo) := by
      have hm : Measurable (uncurry H) := (elasticNormMul_measurable hK j).comp
        (show Measurable (fun z : Angle × Angle => ((z.1,a),z.2)) by fun_prop)
      exact Integrable.of_bound hm.aestronglyMeasurable _
        (Eventually.of_forall fun z => elasticNormMul_bound hB j z.1 z.2 a)
    have hY : Integrable Y phaseTwo := elasticPower_column_integrable hK hB j a
    calc
      _ ≤ ∫ b, ∫ l, H b l ∂phaseTwo ∂phaseTwo := by
        refine integral_mono (elasticPower_column_integrable hK hB (j+1) a)
          hH.integral_prod_left fun b => ?_
        simp only [H, Y, subleadingElasticPower, ← norm_mul]
        exact norm_integral_le_integral_norm _
      _ = ∫ l, (∫ b, ‖K b l‖ ∂phaseTwo) * Y l ∂phaseTwo := by
        rw [integral_integral_swap hH]
        simp only [H, integral_mul_const]
      _ ≤ ∫ l, L * Y l ∂phaseTwo := by
        refine integral_mono ?_ (hY.const_mul L) fun l =>
          mul_le_mul_of_nonneg_right (hCol l) (norm_nonneg _)
        simpa only [uncurry_apply_pair, H, integral_mul_const] using hH.integral_prod_right
      _ ≤ L^((j+1)+1) := by
        rw [integral_const_mul, pow_succ, mul_comm (L^(j+1)) L]
        exact mul_le_mul_of_nonneg_left (ih a) hL

private theorem elasticPower_weighted {K : Angle → Angle → ℂ} {B L : ℝ}
    (hK : Measurable (uncurry K)) (hB : ∀ b a, ‖K b a‖ ≤ B) (hL : 0 ≤ L)
    (hRow : ∀ b, (∫ l, ‖K b l‖ ∂phaseTwo) ≤ L)
    (hCol : ∀ a, (∫ l, ‖K l a‖ ∂phaseTwo) ≤ L)
    (hWeighted : ∀ b a, elasticWeight b a * ‖K b a‖ ≤ L) :
    ∀ j b a, elasticWeight b a * ‖subleadingElasticPower K j b a‖ + 2*L^(j+1) ≤
      3*L*(2*L)^j := by
  intro j
  induction j with
  | zero => intro b a; simpa only [subleadingElasticPower, Nat.zero_add, pow_one, pow_zero, mul_one]
      using (show elasticWeight b a * ‖K b a‖ + 2*L ≤ 3*L by linarith only [hWeighted b a])
  | succ j ih =>
    intro b a
    let X (l : Angle) := ‖K b l‖
    let Y (l : Angle) := ‖subleadingElasticPower K j l a‖
    let W := 3*L*(2*L)^j - 2*L^(j+1)
    have hW (l : Angle) : elasticWeight l a * Y l ≤ W := by
      dsimp only [W, Y]
      linarith only [ih l a]
    have hW₀ : 0 ≤ W :=
      (mul_nonneg (elasticWeight_nonneg a a) (norm_nonneg _)).trans (hW a)
    have hX : Integrable X phaseTwo := elasticKernel_row_integrable hK hB b
    have hY : Integrable Y phaseTwo := elasticPower_column_integrable hK hB j a
    have hXY : Integrable (fun l => X l * Y l) phaseTwo := by
      have hm : Measurable (fun l => X l * Y l) := (elasticNormMul_measurable hK j).comp
        (show Measurable (fun l : Angle => ((b,a),l)) by fun_prop)
      exact Integrable.of_bound hm.aestronglyMeasurable _
        (Eventually.of_forall fun l => elasticNormMul_bound hB j b l a)
    have hPoint (l : Angle) : elasticWeight b a * (X l * Y l) ≤ 2*(L*Y l + X l*W) := by
      calc
        _ ≤ 2*(elasticWeight b l + elasticWeight l a) * (X l * Y l) :=
          mul_le_mul_of_nonneg_right (elasticWeight_triangle b l a)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 2*((elasticWeight b l * X l)*Y l + X l*(elasticWeight l a*Y l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (hWeighted b l) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hW l) (norm_nonneg _))) (by norm_num)
    have hStep : elasticWeight b a * ‖subleadingElasticPower K (j+1) b a‖ ≤
        2*(L*L^(j+1) + L*W) := by
      calc
        _ ≤ elasticWeight b a * (∫ l, X l * Y l ∂phaseTwo) := by
          apply mul_le_mul_of_nonneg_left _ (elasticWeight_nonneg b a)
          simpa only [subleadingElasticPower, X, Y, norm_mul] using
            norm_integral_le_integral_norm (fun l => K b l * subleadingElasticPower K j l a)
        _ = ∫ l, elasticWeight b a * (X l * Y l) ∂phaseTwo := (integral_const_mul _ _).symm
        _ ≤ ∫ l, 2*(L*Y l + X l*W) ∂phaseTwo :=
          integral_mono (hXY.const_mul _) (((hY.const_mul L).add (hX.mul_const W)).const_mul 2) hPoint
        _ = 2*(L*(∫ l, Y l ∂phaseTwo) + (∫ l, X l ∂phaseTwo)*W) := by
          rw [integral_const_mul, integral_add (hY.const_mul L) (hX.mul_const W),
            integral_const_mul, integral_mul_const]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (elasticPower_column_le hK hB hL hCol j a) hL)
          (mul_le_mul_of_nonneg_right (hRow b) hW₀)) (by norm_num)
    calc
      _ ≤ 2*(L*L^(j+1) + L*W) + 2*L^((j+1)+1) := add_le_add hStep le_rfl
      _ = _ := by dsimp only [W]; rw [pow_succ L (j+1), pow_succ (2*L) j]; ring

/-- The terms beyond one integration are cubic in the row, column and weighted
kernel bounds. The estimate is uniform in the two axes. -/
theorem subleadingElasticSeries_remainder {K : Angle → Angle → ℂ} {B L : ℝ}
    (hK : Measurable (uncurry K)) (hB : ∀ b a, ‖K b a‖ ≤ B) (hL : 0 ≤ L)
    (hRow : ∀ b, (∫ l, ‖K b l‖ ∂phaseTwo) ≤ L)
    (hCol : ∀ a, (∫ l, ‖K l a‖ ∂phaseTwo) ≤ L)
    (hWeighted : ∀ b a, subleadingAngle b a * (1-subleadingAngle b a) * ‖K b a‖ ≤ L)
    (hSmall : L ≤ 1/8) (b a : Angle) :
    subleadingAngle b a * (1-subleadingAngle b a) *
      ‖subleadingElasticSeries K b a - K b a - (Complex.I/2)*subleadingElasticPower K 1 b a‖ ≤
      24*L^3 := by
  let f := elasticTerm K b a
  have hNormSum : Summable (fun j => ‖f j‖) := subleadingElasticSeries_summable_norm hB b a
  have hSum : Summable f := hNormSum.of_norm
  have h0 : f 0 = K b a := by norm_num [f, elasticTerm, subleadingElasticPower, Nat.factorial]
  have h1 : f 1 = (Complex.I/2)*subleadingElasticPower K 1 b a := by
    norm_num [f, elasticTerm, Nat.factorial]
  have hTail : subleadingElasticSeries K b a - K b a -
      (Complex.I/2)*subleadingElasticPower K 1 b a = ∑' j : ℕ, f (j+2) := by
    change (∑' j, f j) - K b a - (Complex.I/2)*subleadingElasticPower K 1 b a = _
    rw [← hSum.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
    abel
  change elasticWeight b a * ‖_‖ ≤ _
  rw [hTail, ← Real.norm_of_nonneg (elasticWeight_nonneg b a), ← Complex.norm_real,
    ← norm_mul, ← tsum_mul_left]
  let M := 3*L*(2*L)^2
  have hRatio₀ : 0 ≤ 2*L := by positivity
  have hRatio₁ : 2*L < 1 := by linarith
  have hGeom : HasSum (fun j : ℕ => M*(2*L)^j) (M*(1-2*L)⁻¹) :=
    (hasSum_geometric_of_lt_one hRatio₀ hRatio₁).mul_left M
  refine (tsum_of_norm_bounded hGeom (fun j => ?_)).trans ?_
  · have hTerm : ‖f (j+2)‖ ≤ ‖subleadingElasticPower K (j+2) b a‖ := by
      change ‖elasticTerm K b a (j+2)‖ ≤ _
      rw [elasticTerm_norm]
      apply div_le_self (norm_nonneg _)
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (elasticWeight_nonneg b a)]
    calc
      _ ≤ elasticWeight b a * ‖subleadingElasticPower K (j+2) b a‖ :=
        mul_le_mul_of_nonneg_left hTerm (elasticWeight_nonneg b a)
      _ ≤ elasticWeight b a * ‖subleadingElasticPower K (j+2) b a‖ + 2*L^((j+2)+1) :=
        le_add_of_nonneg_right (by positivity)
      _ ≤ 3*L*(2*L)^(j+2) := elasticPower_weighted hK hB hL hRow hCol hWeighted (j+2) b a
      _ = M*(2*L)^j := by dsimp only [M]; rw [pow_add]; ring
  · have hInv : (1-2*L)⁻¹ ≤ (2 : ℝ) := calc
      _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
    exact (mul_le_mul_of_nonneg_left hInv (by dsimp only [M]; positivity)).trans_eq
      (by dsimp only [M]; ring)

end QG.Scalar.Scattering
