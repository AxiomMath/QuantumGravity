import QG.Canonical.Scattering

/-! The kernel of the nonconstant angular exponential series. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem entryBound_nonneg {B : AngularKernel} {C : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) : 0 ≤ C := by
  let v : Angle := ⟨axis 0, by simp [axis]⟩
  exact (norm_nonneg _).trans (hB v v (0, 0) (0, 0))

private theorem measurable_angularMul_term {B D : AngularKernel}
    (hB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (i j a : Hel) :
    Measurable (fun z : (Angle × Angle) × Angle => B z.1.1 z.2 i a * D z.2 z.1.2 a j) :=
  ((hB i a).comp (measurable_fst.fst.prodMk measurable_snd)).mul
    ((hD a j).comp (measurable_snd.prodMk measurable_fst.snd))

theorem measurable_angularMul {B D : AngularKernel}
    (hB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (i j : Hel) : Measurable (fun z : Angle × Angle => angularMul B D z.1 z.2 i j) := by
  have h : Measurable (fun z : (Angle × Angle) × Angle => ∑ a, B z.1.1 z.2 i a * D z.2 z.1.2 a j) :=
    Finset.measurable_fun_sum _ fun a _ => measurable_angularMul_term hB hD i j a
  exact (h.stronglyMeasurable.integral_prod_right' (ν := phaseTwo)).measurable

theorem measurable_angularPower {B : AngularKernel}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j)) :
    ∀ n i j, Measurable (fun z : Angle × Angle => angularPower B n z.1 z.2 i j) := by
  intro n
  induction n with
  | zero => exact hmeas
  | succ n ih => exact measurable_angularMul hmeas ih

private theorem norm_angularMul_term_le {B D : AngularKernel} {R S : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R) (hD : ∀ v u i j, ‖D v u i j‖ ≤ S)
    (v u w : Angle) (i j a : Hel) : ‖B v w i a * D w u a j‖ ≤ R * S := by
  rw [norm_mul]
  exact mul_le_mul (hB v w i a) (hD w u a j) (norm_nonneg _) (entryBound_nonneg hB)

theorem norm_angularMul_le {B D : AngularKernel} {R S : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R) (hD : ∀ v u i j, ‖D v u i j‖ ≤ S)
    (v u : Angle) (i j : Hel) :
    ‖angularMul B D v u i j‖ ≤ (9 * (R * S)) * phaseTwo.real Set.univ := by
  apply norm_integral_le_of_norm_le_const
  apply Eventually.of_forall
  intro w
  calc
    ‖∑ a, B v w i a * D w u a j‖ ≤ ∑ a, ‖B v w i a * D w u a j‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Hel, R * S := Finset.sum_le_sum fun a _ => norm_angularMul_term_le hB hD v u w i j a
    _ = 9 * (R * S) := by simp [Fintype.card_prod, Hel, Axis]

theorem norm_angularPower_le {B : AngularKernel} {C : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) :
    ∀ n v u i j, ‖angularPower B n v u i j‖ ≤ C * (9 * phaseTwo.real Set.univ * C) ^ n := by
  intro n
  induction n with
  | zero =>
    intro v u i j
    simpa only [angularPower, pow_zero, mul_one] using hB v u i j
  | succ n ih =>
    intro v u i j
    rw [angularPower]
    exact (norm_angularMul_le hB ih v u i j).trans_eq (by rw [pow_succ]; ring)

theorem integrable_angularPower {B : AngularKernel} {C : ℝ}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) (i j : Hel) :
    Integrable (fun z : Angle × Angle => angularPower B n z.1 z.2 i j) (phaseTwo.prod phaseTwo) :=
  Integrable.of_bound (measurable_angularPower hmeas n i j).aestronglyMeasurable _
    (Eventually.of_forall fun z => norm_angularPower_le hB n z.1 z.2 i j)

theorem integrable_angularPower_mul_term {B : AngularKernel} {C : ℝ}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) (v u : Angle) (i j a : Hel) :
    Integrable (fun w => B v w i a * angularPower B n w u a j) phaseTwo := by
  have h := (measurable_angularMul_term hmeas (measurable_angularPower hmeas n) i j a).comp
    (measurable_const.prodMk measurable_id : Measurable (fun w : Angle => ((v, u), w)))
  exact Integrable.of_bound h.aestronglyMeasurable _
    (Eventually.of_forall fun w => norm_angularMul_term_le hB (norm_angularPower_le hB n) v u w i j a)

theorem integrable_angularPower_mul {B : AngularKernel} {C : ℝ}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) (v u : Angle) (i j : Hel) :
    Integrable (fun w => ∑ a, B v w i a * angularPower B n w u a j) phaseTwo :=
  integrable_finsetSum _ fun a _ => integrable_angularPower_mul_term hmeas hB n v u i j a

def angularSeries (B : AngularKernel) : AngularKernel :=
  fun v u i j => ∑' n : ℕ, Complex.I ^ (n + 1) * angularPower B n v u i j / (n + 1).factorial

theorem measurable_angularSeries {B : AngularKernel}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (i j : Hel) : Measurable (fun z : Angle × Angle => angularSeries B z.1 z.2 i j) :=
  Measurable.tsum fun n => (measurable_const.mul (measurable_angularPower hmeas n i j)).div_const _

private theorem angularSeries_majorant_hasSum (C K : ℝ) :
    HasSum (fun n : ℕ => C * (K ^ n / n.factorial)) (C * Real.exp K) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp K).mul_left C

private theorem norm_angularSeries_term_le {B : AngularKernel} {C : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) (v u : Angle) (i j : Hel) :
    ‖Complex.I ^ (n + 1) * angularPower B n v u i j / (n + 1).factorial‖ ≤
      C * ((9 * phaseTwo.real Set.univ * C) ^ n / n.factorial) := by
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_natCast]
  rw [← mul_div_assoc]
  have hR : 0 ≤ 9 * phaseTwo.real Set.univ * C :=
    mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (entryBound_nonneg hB)
  have hfact : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact div_le_div₀ (mul_nonneg (entryBound_nonneg hB) (pow_nonneg hR _))
    (norm_angularPower_le hB n v u i j) (by positivity) hfact

theorem summable_norm_angularSeries {B : AngularKernel}
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) (v u : Angle) (i j : Hel) :
    Summable (fun n : ℕ => ‖Complex.I ^ (n + 1) * angularPower B n v u i j / (n + 1).factorial‖) := by
  obtain ⟨C, hC⟩ := hb
  refine (angularSeries_majorant_hasSum C (9 * phaseTwo.real Set.univ * C)).summable.of_norm_bounded
    fun n => ?_
  rw [norm_norm]
  exact norm_angularSeries_term_le hC n v u i j

theorem angularExp_series {B : AngularKernel}
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) : angularExp B (angularSeries B) :=
  Eventually.of_forall fun v => Eventually.of_forall fun u i j =>
    (summable_norm_angularSeries hb v u i j).of_norm.hasSum

theorem norm_angularSeries_le {B : AngularKernel} {C : ℝ}
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ C) (v u : Angle) (i j : Hel) :
    ‖angularSeries B v u i j‖ ≤ C * Real.exp (9 * phaseTwo.real Set.univ * C) :=
  tsum_of_norm_bounded (angularSeries_majorant_hasSum C (9 * phaseTwo.real Set.univ * C))
    (fun n => norm_angularSeries_term_le hB n v u i j)

theorem integrable_angularSeries {B : AngularKernel}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) (i j : Hel) :
    Integrable (fun z : Angle × Angle => angularSeries B z.1 z.2 i j) (phaseTwo.prod phaseTwo) := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound (measurable_angularSeries hmeas i j).aestronglyMeasurable _
    (Eventually.of_forall fun z => norm_angularSeries_le hC z.1 z.2 i j)

theorem angularHS_series {B : AngularKernel}
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) : angularHS (angularSeries B) := by
  obtain ⟨C, hC⟩ := hb
  unfold angularHS
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine Integrable.of_bound ((measurable_angularSeries hmeas i j).norm.pow_const 2).aestronglyMeasurable
    ((C * Real.exp (9 * phaseTwo.real Set.univ * C)) ^ 2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_angularSeries_le hC z.1 z.2 i j) 2

end QG.Scalar.Scattering
