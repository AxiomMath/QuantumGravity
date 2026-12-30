import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerDecay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Log derivatives of the physical Fourier ray by a spatial change of variables. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private euler_bracket_pos from QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerDecay

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

private def eulerFourierPhase (v x : Space3) : ℂ :=
  Complex.exp ((-2 * Real.pi * ⟪x, v⟫_ℝ : ℝ) * Complex.I)

private def eulerFourierDensity (f : Space3 → ℂ) (v : Space3) (s : ℝ) (x : Space3) : ℂ :=
  eulerFourierPhase v x •
    (Real.exp (-3 * s) • f (Real.exp (-s) • x))

private theorem eulerFourierDensity_integral (f : Space3 → ℂ) (v : Space3) (s : ℝ) :
    (∫ x, eulerFourierDensity f v s x) = 𝓕 f (Real.exp s • v) := by
  let q := Real.exp (-s)
  let g (x : Space3) := eulerFourierPhase (Real.exp s • v) x • f x
  have hq : 0 < q := Real.exp_pos _
  have hExp : Real.exp (-3 * s) = q ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hScale : q * Real.exp s = 1 := by
    rw [show q = Real.exp (-s) from rfl, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : eulerFourierDensity f v s = fun x => q ^ 3 • g (q • x) := by
    funext x
    rw [eulerFourierDensity, hExp, smul_comm]
    simp only [g, eulerFourierPhase, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    rw [← mul_assoc (Real.exp s), mul_comm (Real.exp s), hScale, one_mul]
  rw [he, integral_smul, Measure.integral_comp_smul_of_nonneg volume g q (hR := hq.le),
    show Module.finrank ℝ Space3 = 3 by simp [Space3], smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),
    one_smul, Real.fourier_eq']
  rfl

private theorem eulerFourierDensity_derivative {f : Space3 → ℂ} (hf : ContDiff ℝ 1 f)
    (v x : Space3) (s : ℝ) :
    HasDerivAt (fun u => eulerFourierDensity f v u x)
      (eulerFourierDensity (physicalTraceEuler f) v s x) s := by
  have hExp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have hPrefactor : HasDerivAt (fun u : ℝ => Real.exp (-3 * u)) ((-3) * Real.exp (-3 * s)) s := by
    simpa only [Function.comp_def, id_eq, one_mul, mul_one, mul_comm] using
      (Real.hasDerivAt_exp (-3 * s)).comp s ((hasDerivAt_id s).const_mul (-3))
  have hMove := (hf.differentiable one_ne_zero (Real.exp (-s) • x)).hasFDerivAt.comp_hasDerivAt
    s (hExp.smul_const x)
  convert ((hPrefactor.smul hMove).const_smul (eulerFourierPhase v x)) using 1
  · rfl
  · change eulerFourierPhase v x • (Real.exp (-3 * s) • physicalTraceEuler f (Real.exp (-s) • x)) =
      eulerFourierPhase v x • (Real.exp (-3 * s) • fderiv ℝ f (Real.exp (-s) • x)
        ((-Real.exp (-s)) • x) + ((-3) * Real.exp (-3 * s)) • f (Real.exp (-s) • x))
    congr 1
    rw [physicalTraceEuler, smul_sub, smul_smul, mul_comm (Real.exp _), neg_smul,
      map_neg, smul_neg, sub_eq_add_neg, add_comm]

private theorem eulerFourierDensity_continuous {f : Space3 → ℂ} (hf : Continuous f)
    (v : Space3) (s : ℝ) : Continuous (eulerFourierDensity f v s) := by
  unfold eulerFourierDensity eulerFourierPhase
  fun_prop

private theorem euler_bracket_le_scaled {q A : ℝ} (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hqA : 1 ≤ A * q) (x : Space3) : ScalarModel.bracket x ≤ A * ScalarModel.bracket (q • x) := by
  have hA₀ : 0 ≤ A := by linarith
  have hNorm : ‖x‖ ≤ A * ‖q • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hq, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hqA
  rw [ScalarModel.bracket, ScalarModel.bracket, ← Real.sqrt_sq hA₀, ← Real.sqrt_mul (sq_nonneg A)]
  apply Real.sqrt_le_sqrt
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hNorm 2
  rw [mul_pow] at hsq
  nlinarith [one_le_pow₀ hA (n := 2)]

private theorem eulerFourierDensity_norm_le {f : Space3 → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖f x‖ ≤ B / ScalarModel.bracket x ^ 4) (v x : Space3) {s D : ℝ} (hD : |s| ≤ D) :
    ‖eulerFourierDensity f v s x‖ ≤ (Real.exp D ^ 7 * B) / ScalarModel.bracket x ^ 4 := by
  let A := Real.exp D
  let q := Real.exp (-s)
  have hA : 1 ≤ A := Real.one_le_exp (le_trans (abs_nonneg _) hD)
  have hA₀ : 0 < A := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  have hqA : 1 ≤ A*q := by
    rw [show A = Real.exp D from rfl, show q = Real.exp (-s) from rfl, ← Real.exp_add]
    exact Real.one_le_exp (by linarith [(le_abs_self s).trans hD])
  have hBracket := euler_bracket_le_scaled hA hq.le hqA x
  have hPrefactor : Real.exp (-3 * s) ≤ A ^ 3 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change -3 * s ≤ (3 : ℝ) * D
    linarith [(neg_le_abs s).trans hD]
  rw [eulerFourierDensity, norm_smul, eulerFourierPhase, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ A ^ 3 * (B / ScalarModel.bracket (q • x) ^ 4) :=
      mul_le_mul hPrefactor (h (q • x)) (norm_nonneg _) (pow_nonneg hA₀.le _)
    _ ≤ A ^ 3 * (A ^ 4 * B / ScalarModel.bracket x ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA₀.le _)
      have hDenom := pow_le_pow_left₀ (euler_bracket_pos x).le hBracket 4
      rw [mul_pow] at hDenom
      rw [div_le_div_iff₀ (pow_pos (euler_bracket_pos _) _) (pow_pos (euler_bracket_pos _) _)]
      exact (mul_le_mul_of_nonneg_left hDenom hB).trans_eq (by ring)
    _ = _ := by
      change A ^ 3 * (A ^ 4 * B / ScalarModel.bracket x ^ 4) = (A ^ 7 * B) / ScalarModel.bracket x ^ 4
      ring

private theorem eulerFourierDensity_bound_integrable (B : ℝ) :
    Integrable (fun x : Space3 => B / ScalarModel.bracket x ^ 4) := by
  simpa only [div_eq_mul_inv, radialDecayWeight] using radialDecayWeight_integrable.const_mul B

/-- One log derivative is the Fourier transform of the spatial Euler density
on the same ray. The two spatial decay bounds supply the dominated derivative. -/
theorem physicalTrace_fourier_log_hasDerivAt {f : Space3 → ℂ} (hf : ContDiff ℝ 1 f)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₀ : ∀ x, ‖f x‖ ≤ B / ScalarModel.bracket x ^ 4)
    (h₁ : ∀ x, ‖physicalTraceEuler f x‖ ≤ C / ScalarModel.bracket x ^ 4)
    (v : Space3) (s : ℝ) :
    HasDerivAt (fun u : ℝ => 𝓕 f (Real.exp u • v))
      (𝓕 (physicalTraceEuler f) (Real.exp s • v)) s := by
  have hE : Continuous (physicalTraceEuler f) :=
    (hf.continuous.const_smul (-3 : ℝ)).sub ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_id)
  have hInt : Integrable (eulerFourierDensity f v s) := by
    refine (eulerFourierDensity_bound_integrable (Real.exp |s| ^ 7 * B)).mono'
      (eulerFourierDensity_continuous hf.continuous v s).aestronglyMeasurable ?_
    exact .of_forall fun x => eulerFourierDensity_norm_le hB h₀ v x le_rfl
  let U := Metric.ball s 1
  have hDom : ∀ᵐ x ∂(volume : Measure Space3), ∀ u ∈ U,
      ‖eulerFourierDensity (physicalTraceEuler f) v u x‖ ≤
        (Real.exp (|s| + 1) ^ 7 * C) / ScalarModel.bracket x ^ 4 := by
    refine .of_forall (fun x u hu => eulerFourierDensity_norm_le hC h₁ v x ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith [abs_sub_abs_le_abs_sub u s]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s zero_lt_one)
    (.of_forall fun u => (eulerFourierDensity_continuous hf.continuous v u).aestronglyMeasurable)
    hInt (eulerFourierDensity_continuous hE v s).aestronglyMeasurable hDom
    (eulerFourierDensity_bound_integrable _) (.of_forall fun x u _ =>
      eulerFourierDensity_derivative hf v x u)).2
  simpa only [eulerFourierDensity_integral] using hd

/-- The real log-coordinate derivatives on a ray are exactly the
Fourier transforms of the iterated Euler densities at the original frequency. -/
theorem physicalTrace_fourier_iterated_log_deriv {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f)
    (hDecay : ∀ n, ∃ B ≥ (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤
      B / ScalarModel.bracket x ^ (4 + n))
    (v : Space3) (p : ℕ) :
    iteratedDeriv p (fun u : ℝ => 𝓕 f (Real.exp u • v)) =
      fun u : ℝ => 𝓕 (physicalTraceEulerIterate f p) (Real.exp u • v) := by
  have hFamily : ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ (univ : Set Unit), ∀ x,
      ‖iteratedFDeriv ℝ n ((fun _ : Unit => f) t) x‖ ≤ B / ScalarModel.bracket x ^ (4 + n) := by
    intro n
    obtain ⟨B, hB, hx⟩ := hDecay n
    exact ⟨B, hB, fun _ _ => hx⟩
  have hAll (n : ℕ) := physicalTraceEulerIterate_spatial_decay (fun _ _ => hf) hFamily n
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    obtain ⟨B, hB, h₀⟩ := (hAll p).2 0
    obtain ⟨C, hC, h₁⟩ := (hAll (p+1)).2 0
    have hb₀ (x : Space3) : ‖physicalTraceEulerIterate f p x‖ ≤ B / ScalarModel.bracket x ^ 4 := by
      simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using h₀ () (mem_univ ()) x
    have hb₁ (x : Space3) : ‖physicalTraceEuler (physicalTraceEulerIterate f p) x‖ ≤
        C / ScalarModel.bracket x ^ 4 := by
      simpa only [norm_iteratedFDeriv_zero, Nat.add_zero, physicalTraceEulerIterate]
        using h₁ () (mem_univ ()) x
    exact (physicalTrace_fourier_log_hasDerivAt
      (((hAll p).1 () (mem_univ ())).of_le (by simp)) hB hC hb₀ hb₁ v s).deriv

end QG.Scalar.Geometry
