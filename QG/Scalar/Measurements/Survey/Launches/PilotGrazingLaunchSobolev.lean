import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

/-! Uniform weighted Fourier energy for the unnormalized compact launch. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped ContDiff Matrix SchwartzMap

open private launchWave launchEvaluate launchEvaluate_append launchEvaluate_smooth
  launchPartial launchEvaluate_partial from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchForm
open private launchPolyWeight launchPolyWeight_nonneg launchPoly_word_bound
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPoly
open private physical_complex_parseval_sq
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical
open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier
open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1500000

private abbrev initialMatrix := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)

private theorem initialMatrix_symm : initialMatrixᵀ = initialMatrix := by
  simp [initialMatrix, Matrix.transpose_smul]

private theorem launchSobolev_wave (q : MvPolynomial (Fin 3) ℂ) :
    ∃ A ≥ (0 : ℝ), ∀ l > (0 : ℝ), ∀ y p : Space3,
      Integrable (fun z => ‖launchWave initialMatrix l y p q z‖^2) volume ∧
      (∫ z, ‖launchWave initialMatrix l y p q z‖^2) = A := by
  let R := max 1 (launchPolyWeight q)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨_, _, make⟩ := pilotGrazingSchwartz q.totalDegree hR
  have hEntry (i j : Fin 3) : ‖initialMatrix i j‖ ≤ R := by
    apply le_trans _ hR
    by_cases hij : i = j <;> simp [initialMatrix, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag initialMatrix x := by
    rw [initialMatrix, grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  have hCoeff (h : Fin 3 →₀ ℕ) : ‖AddMonoidAlgebra.coeff q h‖ ≤ R := by
    by_cases hm : h ∈ q.support
    · exact (Finset.single_le_sum (f := fun a => ‖AddMonoidAlgebra.coeff q a‖)
        (fun _ _ => norm_nonneg _) hm).trans (le_max_right _ _)
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact zero_le_one.trans hR
  obtain ⟨f, hf, _⟩ := make initialMatrix q initialMatrix_symm hEntry hImag le_rfl hCoeff
  let w (x : Space3) := ‖f x‖^2
  have hw : Integrable w volume :=
    (f.memLp 2 (volume : Measure Space3)).integrable_norm_pow (by decide)
  refine ⟨∫ x, w x, integral_nonneg (fun _ => sq_nonneg _), fun l hl y p => ?_⟩
  have hDensity (z : Space3) : ‖launchWave initialMatrix l y p q z‖^2 =
      l^3 * w (l • (z-y)) := by
    rw [launchWave, pilotGrazingWave, ← hf (l • (z-y))]
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg l)), phase_norm, mul_one]
    rw [mul_pow, mul_pow, Real.sq_sqrt hl.le]
    change l^2 * l * w (l • (z-y)) = _
    rw [← pow_succ]
  simp_rw [hDensity]
  refine ⟨((hw.comp_smul hl.ne').comp_sub_right y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => w (l • z)) y,
    Measure.integral_comp_smul_of_nonneg volume w l (hR := hl.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]

private theorem launchSobolev_term (t : PilotGrazingLaunchTerm) {V : ℝ} (hV : 0 ≤ V) :
    ∃ A ≥ (0 : ℝ), ∀ l ≥ (1 : ℝ), ∀ y p : Space3, ‖p‖ ≤ V →
      let f := launchEvaluate [t] initialMatrix l y p
      Integrable (fun z => ‖f z‖^2) volume ∧ (∫ z, ‖f z‖^2) ≤ A := by
  obtain ⟨B, hB, hBound⟩ := t.compact.exists_bound_iteratedFDeriv t.smooth 0
  obtain ⟨A, hA, hWave⟩ := launchSobolev_wave t.poly
  let C := B * V^t.word.length
  refine ⟨C^2 * A, mul_nonneg (sq_nonneg _) hA, fun l hl y p hp => ?_⟩
  intro f
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hPoint (z : Space3) : ‖f z‖^2 ≤ C^2 * ‖launchWave initialMatrix l y p t.poly z‖^2 := by
    have hCoefficient : ‖t.coefficient z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using hBound 0 le_rfl z
    have hValue : ‖t.value z p‖ ≤ C := by
      rw [PilotGrazingLaunchTerm.value, norm_mul]
      exact mul_le_mul hCoefficient (launchPoly_word_bound t.word hV p hp) (norm_nonneg _) hB
    have hScale : ‖(l : ℂ)⁻¹ ^ t.order‖ ≤ 1 := by
      rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
      exact pow_le_one₀ (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl)
    have hNorm : ‖f z‖ ≤ C * ‖launchWave initialMatrix l y p t.poly z‖ := by
      simp only [f, launchEvaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul hScale hValue (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (norm_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm _
  obtain ⟨hWaveInt, hWaveEq⟩ := hWave l hl₀ y p
  have hMajor := hWaveInt.const_mul (C^2)
  have hInt : Integrable (fun z => ‖f z‖^2) volume := by
    refine hMajor.mono'
      ((launchEvaluate_smooth [t] initialMatrix l y p).continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint z
  refine ⟨hInt, (integral_mono hInt hMajor hPoint).trans_eq ?_⟩
  rw [integral_const_mul, hWaveEq]

private theorem launchSobolev_listMass (s : List PilotGrazingLaunchTerm) {V : ℝ} (hV : 0 ≤ V) :
    ∃ A ≥ (0 : ℝ), ∀ l ≥ (1 : ℝ), ∀ y p : Space3, ‖p‖ ≤ V →
      let f := launchEvaluate s initialMatrix l y p
      Integrable (fun z => ‖f z‖^2) volume ∧ (∫ z, ‖f z‖^2) ≤ A := by
  induction s with
  | nil =>
    refine ⟨0, le_rfl, fun l _ y p _ => ?_⟩
    simp [launchEvaluate]
  | cons t s ih =>
    obtain ⟨A, hA, hs⟩ := ih
    obtain ⟨B, hB, ht⟩ := launchSobolev_term t hV
    refine ⟨2*(B+A), by positivity, fun l hl y p hp => ?_⟩
    intro f
    let ft := launchEvaluate [t] initialMatrix l y p
    let fs := launchEvaluate s initialMatrix l y p
    obtain ⟨hIt, hMt⟩ := ht l hl y p hp
    obtain ⟨hIs, hMs⟩ := hs l hl y p hp
    have hMajor : Integrable (fun x => 2*(‖ft x‖^2 + ‖fs x‖^2)) volume :=
      (hIt.add hIs).const_mul _
    have hPoint (x : Space3) : ‖f x‖^2 ≤ 2*(‖ft x‖^2 + ‖fs x‖^2) := by
      rw [show f x = ft x + fs x from launchEvaluate_append [t] s initialMatrix l y p x]
      calc
        _ ≤ (‖ft x‖ + ‖fs x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
        _ ≤ _ := by nlinarith [sq_nonneg (‖ft x‖ - ‖fs x‖)]
    have hInt : Integrable (fun z => ‖f z‖^2) volume := by
      refine hMajor.mono'
        ((launchEvaluate_smooth (t :: s) initialMatrix l y p).continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint z
    refine ⟨hInt, (integral_mono hInt hMajor hPoint).trans ?_⟩
    rw [integral_const_mul, integral_add hIt hIs]
    exact mul_le_mul_of_nonneg_left (add_le_add hMt hMs) (by norm_num)

private def launchSobolev_density (m : ℕ) (l : ℝ) (g : 𝓢(Space3, ℂ)) (u : Space3) : ℝ :=
  ((1 + ‖u‖/l^2)^m * ‖faceFlatComplexFourier g u‖)^2

private theorem launchSobolev_derivative_norm (i : Axis) (l : ℝ) (g : 𝓢(Space3, ℂ)) (u : Space3) :
    ‖faceFlatComplexFourier (((l : ℂ)^2)⁻¹ • grazingSchwartzD i g) u‖ =
      (l^2)⁻¹ * ‖u i‖ * ‖faceFlatComplexFourier g u‖ := by
  rw [faceFlatComplexFourier_eq_grazing, faceFlatComplexFourier_eq_grazing, map_smul,
    grazingComplexFourier_D]
  simp only [smul_apply, smul_eq_mul, grazingSchwartzX_apply, grazingCoordinate,
    norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_I, one_mul]
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (sq_nonneg l), mul_assoc]

private theorem launchSobolev_step (m : ℕ) (l : ℝ) (g : 𝓢(Space3, ℂ)) (u : Space3) :
    launchSobolev_density (m+1) l g u ≤
      2*(launchSobolev_density m l g u +
        ∑ i : Axis, launchSobolev_density m l (((l : ℂ)^2)⁻¹ • grazingSchwartzD i g) u) := by
  let w := 1 + ‖u‖/l^2
  let F := ‖faceFlatComplexFourier g u‖
  let d := ‖u‖/l^2
  have hSum : (∑ i : Axis, launchSobolev_density m l
      (((l : ℂ)^2)⁻¹ • grazingSchwartzD i g) u) = d^2 * (w^m * F)^2 := by
    simp only [launchSobolev_density, launchSobolev_derivative_norm, ← show w = 1 + ‖u‖/l^2 from rfl]
    calc
      _ = ∑ i : Axis, ((l^2)⁻¹^2 * (w^m * F)^2) * (u i)^2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
        dsimp only [d]
        rw [div_eq_mul_inv, mul_pow]
        ring
  rw [hSum]
  change (w^(m+1) * F)^2 ≤ 2*((w^m * F)^2 + d^2 * (w^m * F)^2)
  have h : w^2 ≤ 2*(1+d^2) := by
    change (1+d)^2 ≤ _
    nlinarith [sq_nonneg (1-d)]
  calc
    _ = (w^m * F)^2 * w^2 := by rw [pow_succ w m]; ring
    _ ≤ (w^m * F)^2 * (2*(1+d^2)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

private theorem launchSobolev_list (m : ℕ) (s : List PilotGrazingLaunchTerm) {V : ℝ} (hV : 0 ≤ V) :
    ∃ A ≥ (0 : ℝ), ∀ l ≥ (1 : ℝ), ∀ y p : Space3, ‖p‖ ≤ V →
      ∀ g : 𝓢(Space3, ℂ), (∀ x, g x = launchEvaluate s initialMatrix l y p x) →
        Integrable (launchSobolev_density m l g) volume ∧ (∫ u, launchSobolev_density m l g u) ≤ A := by
  induction m generalizing s with
  | zero =>
    obtain ⟨A, hA, hMass⟩ := launchSobolev_listMass s hV
    refine ⟨A, hA, fun l hl y p hp g hg => ?_⟩
    have hZero : launchSobolev_density 0 l g = fun u => ‖faceFlatComplexFourier g u‖^2 := by
      funext u
      simp [launchSobolev_density]
    rw [hZero]
    refine ⟨((faceFlatComplexFourier g).memLp 2 volume).integrable_norm_pow (by decide), ?_⟩
    rw [physical_complex_parseval_sq]
    simpa only [hg] using (hMass l hl y p hp).2
  | succ m ih =>
    obtain ⟨A, hA, hMain⟩ := ih s
    choose B hB hPart using fun i : Axis => ih (launchPartial initialMatrix i s)
    have hSumB : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
    refine ⟨2*(A + ∑ i, B i), by positivity, fun l hl y p hp g hg => ?_⟩
    let G (i : Axis) := ((l : ℂ)^2)⁻¹ • grazingSchwartzD i g
    have hG (i : Axis) (x : Space3) : G i x =
        launchEvaluate (launchPartial initialMatrix i s) initialMatrix l y p x := by
      have hl₀ : 0 < l := zero_lt_one.trans_le hl
      have hne : (l : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hl₀.ne')
      change ((((l : ℂ)^2)⁻¹ • grazingSchwartzD i g) : 𝓢(Space3, ℂ)) x = _
      rw [smul_apply, smul_eq_mul, grazingSchwartzD_apply, grazingD,
        funext hg, launchEvaluate_partial s initialMatrix initialMatrix_symm l hl₀,
        ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    obtain ⟨hInt₀, hEst₀⟩ := hMain l hl y p hp g hg
    have hEach (i : Axis) := hPart i l hl y p hp (G i) (hG i)
    have hIntSum : Integrable (fun u => ∑ i : Axis, launchSobolev_density m l (G i) u) volume :=
      integrable_finsetSum _ fun i _ => (hEach i).1
    have hMajor : Integrable (fun u => 2*(launchSobolev_density m l g u +
        ∑ i : Axis, launchSobolev_density m l (G i) u)) volume := (hInt₀.add hIntSum).const_mul _
    have hCont : Continuous (launchSobolev_density (m+1) l g) := by
      unfold launchSobolev_density
      exact (((continuous_const.add (continuous_norm.div_const _)).pow _).mul
        (faceFlatComplexFourier g).continuous.norm).pow _
    have hPoint (u : Space3) := launchSobolev_step m l g u
    have hInt : Integrable (launchSobolev_density (m+1) l g) volume :=
      hMajor.mono' hCont.aestronglyMeasurable (ae_of_all _ fun u => by
        simpa only [launchSobolev_density, Real.norm_of_nonneg (sq_nonneg _)] using hPoint u)
    refine ⟨hInt, (integral_mono hInt hMajor hPoint).trans ?_⟩
    rw [integral_const_mul, integral_add hInt₀ hIntSum,
      integral_finsetSum _ (fun i _ => (hEach i).1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hEst₀ (Finset.sum_le_sum fun i _ => (hEach i).2))
      (by norm_num)

/-- Every fixed graph order is bounded uniformly in the launch scale and centre,
with the carrier restricted to a fixed ball. -/
theorem pilotGrazingLaunchSobolev (χ : ContDiffBump (0 : Space3))
    (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (b : ℂ) {V : ℝ} (hV : 0 ≤ V) (m : ℕ) :
    ∃ R ≥ (1:ℝ), ∀ l ≥ (1:ℝ), ∀ (y p : Space3), ‖p‖ ≤ V →
      ∀ (i j : Axis) (g : 𝓢(Space3, ℂ)),
        (∀ x, g x = pilotGrazingLaunchTensor χ a b l y p i j x) →
        let f := fun u => (1+‖u‖/l^2)^m * ‖faceFlatComplexFourier g u‖
        Integrable (fun u => (f u)^2) volume ∧ (∫ u, (f u)^2) ≤ R^2 := by
  choose s hs using fun i j : Axis => pilotGrazingLaunchForm χ i j a ha hc b
  choose A hA hList using fun d : Axis × Axis => launchSobolev_list m (s d.1 d.2) hV
  let C := ∑ d : Axis × Axis, A d
  let R := max 1 (Real.sqrt C)
  have hC : 0 ≤ C := Finset.sum_nonneg fun d _ => hA d
  have hR : C ≤ R^2 := by
    rw [← Real.sq_sqrt hC]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  refine ⟨R, le_max_left _ _, fun l hl y p hp i j g hg => ?_⟩
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hTensor (x : Space3) : g x = launchEvaluate (s i j) initialMatrix l y p x := by
    rw [hg, pilotGrazingLaunchTensor]
    rw [(hs i j).2.2 l hl₀ y p x, ← mul_assoc, Complex.ofReal_inv, ← mul_pow,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl₀.ne'), one_pow, one_mul]
    rfl
  obtain ⟨hInt, hEst⟩ := hList (i,j) l hl y p hp g hTensor
  exact ⟨hInt, hEst.trans ((Finset.single_le_sum (f := A)
    (fun d _ => hA d) (Finset.mem_univ (i,j))).trans hR)⟩

end QG.Scalar.Measurements.Stations
