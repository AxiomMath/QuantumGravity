import QG.Scalar.Measurements.Area.Synthesis.MeshGaussian
import QG.Scalar.Measurements.Area.Synthesis.DifferenceGaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Exceptional square-integral control from the actual fourth moments
of the deterministic Gaussian columns. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

private theorem lpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (h : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ y, ‖f y‖^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem lpNorm_four_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (h : AEStronglyMeasurable f μ) :
    lpNorm f 4 μ ^ 4 = ∫ y, ‖f y‖^4 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h]
  norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

/-- The loss from discarding an event is its probability to the power
one fourth, applied to an ordinary Gaussian fourth norm. -/
theorem gaussian_restrict_lpNorm_le (f : (ℕ → ℝ) → ℂ) (hf : MemLp f 4 Gaussian.law)
    (D : Set (ℕ → ℝ)) (hD : MeasurableSet D) :
    lpNorm f 2 (Gaussian.law.restrict D) ≤ lpNorm f 4 Gaussian.law *
      Real.sqrt (Real.sqrt (Gaussian.law.real D)) := by
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))).mp
  rw [lpNorm_two_sq hf.aestronglyMeasurable.restrict, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine (gaussian_squareIntegral_on_event_le f hf D hD).trans_eq ?_
  rw [← lpNorm_four_pow hf.aestronglyMeasurable,
    show lpNorm f 4 Gaussian.law ^ 4 = (lpNorm f 4 Gaussian.law ^ 2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

private theorem lpNorm_fun_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (c : ℂ) (f : Ω → ℂ) :
    lpNorm (fun x => c * f x) p μ = ‖c‖ * lpNorm f p μ := by
  change lpNorm (c • f) p μ = _
  rw [lpNorm_const_smul]
  rfl

private theorem bounded_product_memLp_fourth (m v : (ℕ → ℝ) → ℂ)
    (hm : AEStronglyMeasurable m Gaussian.law) (hv : MemLp v 4 Gaussian.law)
    {B : ℝ} (hB : 0 ≤ B) (hmB : ∀ᵐ y ∂Gaussian.law, ‖m y‖ ≤ B) :
    MemLp (fun y => m y * v y) 4 Gaussian.law ∧
      lpNorm (fun y => m y * v y) 4 Gaussian.law ≤ B * lpNorm v 4 Gaussian.law := by
  have ha : AEStronglyMeasurable (fun y => m y * v y) Gaussian.law :=
    hm.mul hv.aestronglyMeasurable
  have hDom : ∀ᵐ y ∂Gaussian.law, ‖m y * v y‖ ≤ ‖(B : ℂ) * v y‖ := by
    filter_upwards [hmB] with y hy
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hg : MemLp (fun y => (B : ℂ) * v y) 4 Gaussian.law := hv.const_mul _
  have hf := hg.mono ha hDom
  refine ⟨hf, ?_⟩
  have hLe := ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae (p := (4 : ℝ≥0∞)) ha hDom)
  simpa only [toReal_eLpNorm, lpNorm_fun_const_mul, Complex.norm_real,
    Real.norm_of_nonneg hB] using hLe

/-- The moment budget of the assembled column pays the full normalized
difference coefficient, with each deterministic vertex counted once. -/
theorem conditionalColumn_memLp_fourth {K : Hilbert} {c : Constants} (S : Sectors K)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (uU uV corrected : realFrameSpace) (q : WickForm) :
    MemLp (fun y => Complex.exp (conditionalExponent A hL b uU uV corrected q y)) 4 Gaussian.law := by
  have hW (u : realFrameSpace) : AEStronglyMeasurable (fun y => whiteLinear b u y) Gaussian.law :=
    Lp.aestronglyMeasurable _
  have hQ (q₀ : WickForm) : AEStronglyMeasurable (fun y => q₀.quadraticPart.random b y) Gaussian.law :=
    Lp.aestronglyMeasurable _
  have hP : AEStronglyMeasurable (physicalCenteredWick A hL b uV) Gaussian.law :=
    (hQ _).const_mul _
  have hm : AEStronglyMeasurable (fun y =>
      Complex.exp (conditionalExponent A hL b uU uV corrected q y)) Gaussian.law := by
    unfold conditionalExponent
    fun_prop
  apply (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).1
  simp only [ENNReal.toReal_ofNat, Complex.norm_exp, conditionalExponent_re]
  convert whiteLinear_exp_integrable S b (uV - uU) 2 using 1
  funext y
  norm_num
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem conditionalColumn_lpNorm_fourth {K : Hilbert} {c : Constants} (S : Sectors K)
    (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (uU uV corrected : realFrameSpace) (q : WickForm) :
    lpNorm (fun y => Complex.exp (conditionalExponent A hL b uU uV corrected q y)) 4
      Gaussian.law = Real.exp (‖uV - uU‖^2 / 2) := by
  apply (pow_left_inj₀ lpNorm_nonneg (Real.exp_pos _).le (by norm_num : (4 : ℕ) ≠ 0)).mp
  rw [lpNorm_four_pow (conditionalColumn_memLp_fourth S A hL b uU uV corrected q).aestronglyMeasurable,
    conditionalColumn_fourth S A hL b uU uV corrected q, ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem mesh_column_lpNorm_fourth {κ η α : Type} [Fintype κ] [Fintype η] [DecidableEq α]
    {δ : ℝ} (hδ : 0 < δ) (J : η → Finset α) (D : κ → Set (ℕ → ℝ))
    (F : κ → η → Finset α → (ℕ → ℝ) → ℂ) (m : κ → η → (ℕ → ℝ) → ℂ)
    (B P : κ → η → ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hD : ∀ i, MeasurableSet (D i))
    (hm : ∀ i j, AEStronglyMeasurable (m i j) Gaussian.law)
    (hmB : ∀ i j, ∀ᵐ y ∂Gaussian.law, ‖m i j y‖ ≤ B i j)
    (hF : ∀ i j V, V ⊆ J j → MemLp (F i j V) 4 Gaussian.law)
    (hP : ∀ i j V, V ⊆ J j → lpNorm (F i j V) 4 Gaussian.law ≤ P i j) :
    let actual (y : ℕ → ℝ) := ∑ i, (D i).indicator (fun z => ∑ j, m i j z *
      normalizedDifference δ (J j) (fun V => F i j V z)) y
    MemLp actual 4 Gaussian.law ∧ lpNorm actual 4 Gaussian.law ≤
      ∑ i, ∑ j, B i j * ((2 / δ) ^ (J j).card * P i j) := by
  classical
  intro actual
  let term (i : κ) (j : η) (V : Finset α) (y : ℕ → ℝ) :=
    differenceCoefficient δ (J j) V * ((D i).indicator (m i j) y * F i j V y)
  have hTerm i j V (hV : V ∈ (J j).powerset) :
      MemLp (term i j V) 4 Gaussian.law ∧
        lpNorm (term i j V) 4 Gaussian.law ≤ δ⁻¹ ^ (J j).card * (B i j * P i j) := by
    have hmD := (hm i j).indicator (hD i)
    have hBd : ∀ᵐ y ∂Gaussian.law, ‖(D i).indicator (m i j) y‖ ≤ B i j := by
      filter_upwards [hmB i j] with y hy
      by_cases hh : y ∈ D i
      · simpa only [indicator_of_mem hh] using hy
      · simpa only [indicator_of_notMem hh, norm_zero] using hB i j
    obtain ⟨hmem, hLe⟩ := bounded_product_memLp_fourth _ _ hmD
      (hF i j V (mem_powerset.mp hV)) (hB i j) hBd
    refine ⟨hmem.const_mul _, ?_⟩
    dsimp only [term]
    rw [lpNorm_fun_const_mul, differenceCoefficient_norm hδ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hLe.trans (mul_le_mul_of_nonneg_left (hP i j V (mem_powerset.mp hV)) (hB i j))
  let choice (i : κ) (j : η) := ∑ V ∈ (J j).powerset, term i j V
  have hChoice i j : MemLp (choice i j) 4 Gaussian.law ∧
      lpNorm (choice i j) 4 Gaussian.law ≤ B i j * ((2 / δ) ^ (J j).card * P i j) := by
    refine ⟨memLp_finsetSum' _ fun V hV => (hTerm i j V hV).1, ?_⟩
    refine (lpNorm_sum_le (fun V hV => (hTerm i j V hV).1) (by norm_num)).trans ?_
    refine (sum_le_sum (fun V hV => (hTerm i j V hV).2)).trans_eq ?_
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, div_eq_mul_inv]
    ring
  have hEq : actual = ∑ i, ∑ j, choice i j := by
    funext y
    simp only [actual, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    by_cases hi : y ∈ D i
    · rw [indicator_of_mem hi]
      refine sum_congr rfl fun j _ => ?_
      simp only [choice, Finset.sum_apply, term, indicator_of_mem hi, normalizedDifference_eq_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp only [indicator_of_notMem hi, choice, Finset.sum_apply, term, zero_mul, mul_zero, sum_const_zero]
  rw [hEq]
  have hInner (i : κ) : MemLp (∑ j, choice i j) 4 Gaussian.law :=
    memLp_finsetSum' _ fun j _ => (hChoice i j).1
  refine ⟨memLp_finsetSum' _ fun i _ => hInner i,
    (lpNorm_sum_le (fun i _ => hInner i) (by norm_num)).trans ?_⟩
  exact sum_le_sum fun i _ => (lpNorm_sum_le (fun j _ => (hChoice i j).1) (by norm_num)).trans
    (sum_le_sum fun j _ => (hChoice i j).2)

/-- The exceptional square integral is sufficient whenever the sum of the
fourth norms times the fourth root of the event mass fits the error budget. -/
theorem gaussian_exceptional_square_le (target actual : (ℕ → ℝ) → ℂ)
    (ht : MemLp target 4 Gaussian.law) (ha : MemLp actual 4 Gaussian.law)
    (D : Set (ℕ → ℝ)) (hD : MeasurableSet D) {e : ℝ} (he : 0 ≤ e)
    (hBudget : (lpNorm target 4 Gaussian.law + lpNorm actual 4 Gaussian.law) *
      Real.sqrt (Real.sqrt (Gaussian.law.real D)) ≤ e) :
    (∫ y in D, ‖target y - actual y‖^2 ∂Gaussian.law) ≤ e^2 := by
  have hd := ht.sub ha
  change (∫ y in D, ‖(target - actual) y‖^2 ∂Gaussian.law) ≤ e^2
  rw [← lpNorm_two_sq hd.aestronglyMeasurable.restrict]
  apply (sq_le_sq₀ lpNorm_nonneg he).2
  exact (gaussian_restrict_lpNorm_le _ hd D hD).trans <|
    (mul_le_mul_of_nonneg_right (lpNorm_sub_le ht (by norm_num)) (by positivity)).trans hBudget

end QG.Scalar.Measurements.Area.Synthesis
