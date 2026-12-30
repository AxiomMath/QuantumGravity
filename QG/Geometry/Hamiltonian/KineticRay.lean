import QG.Geometry.Hamiltonian.MatrixRay

/-! Taylor coefficients of the pointwise kinetic density on a real ray. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

def gradPair (M : Mat3) (a : Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * a i * a j

def kineticRay (H Z L : ℝ → Mat3) (w : ℝ → ℝ) (πs : ℝ) (a : Axis → ℝ) (t : ℝ) : ℝ :=
  w t / 2 * ((H t * Z t * H t * Z t).trace - (H t * Z t).trace ^ 2 / 2 + (t * πs) ^ 2) +
    t ^ 2 / 2 * gradPair (L t) a

private theorem gradPair_one (a : Axis → ℝ) : gradPair 1 a = ∑ i, (a i) ^ 2 := by
  simp [gradPair, Matrix.one_apply, ite_mul, pow_two]

private theorem gradPair_add (M N : Mat3) (a : Axis → ℝ) :
    gradPair (M + N) a = gradPair M a + gradPair N a := by
  simp only [gradPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem gradPair_neg (M : Mat3) (a : Axis → ℝ) : gradPair (-M) a = -gradPair M a := by
  simp only [gradPair, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem gradPair_smul (r : ℝ) (M : Mat3) (a : Axis → ℝ) :
    gradPair (r • M) a = r * gradPair M a := by
  simp only [gradPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private theorem gradPair_analytic {L : ℝ → Mat3} (hL : RayMat L) (a : Axis → ℝ) :
    AnalyticAt ℝ (fun t => gradPair (L t) a) 0 := by
  simp only [gradPair]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    ((hL i j).mul analyticAt_const).mul analyticAt_const

private theorem rayCoeff_gradPair {L : ℝ → Mat3} (hL : RayMat L) (a : Axis → ℝ) (n : ℕ) :
    rayCoeff n (fun t => gradPair (L t) a) = gradPair (matCoeff n L) a := by
  simp only [gradPair, matCoeff_apply]
  rw [rayCoeff_sum (F := fun i t => ∑ j, L t i j * a i * a j) n _
    (fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      ((hL i j).mul analyticAt_const).mul analyticAt_const)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rayCoeff_sum (F := fun j t => L t i j * a i * a j) n _
    (fun j _ => ((hL i j).mul analyticAt_const).mul analyticAt_const)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rayCoeff, iteratedDeriv_mul_const_field]
  ring

private theorem rayCoeff_monomial (n m : ℕ) :
    rayCoeff n (fun t : ℝ => t ^ m) = if n = m then 1 else 0 := by
  unfold rayCoeff
  rw [iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst m
    simp [show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero]
  · simp [h]

private theorem quadratic_analytic : AnalyticAt ℝ (fun t : ℝ => t ^ 2 / 2) 0 :=
  (analyticAt_id.pow 2).div_const

private theorem scalar_square_analytic (πs : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (t * πs) ^ 2) 0 :=
  (analyticAt_id.mul analyticAt_const).pow 2

private theorem rayCoeff_quadratic_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    rayCoeff n (fun t : ℝ => t ^ 2 / 2 * f t) =
      if 2 ≤ n then rayCoeff (n - 2) f / 2 else 0 := by
  have h (i : ℕ) : rayCoeff i (fun t : ℝ => t ^ 2 / 2) = if i = 2 then 1 / 2 else 0 := by
    rw [rayCoeff_div, rayCoeff_monomial]
    split <;> simp
  have hmem : 2 ∈ Finset.range (n + 1) ↔ 2 ≤ n := by simp only [Finset.mem_range]; omega
  rw [rayCoeff_mul n quadratic_analytic hf]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', hmem]
  congr 1
  ring

private theorem kineticRay_eq (H Z L : ℝ → Mat3) (w : ℝ → ℝ) (πs : ℝ) (a : Axis → ℝ) :
    kineticRay H Z L w πs a = fun t =>
      w t * (((H t * Z t) * (H t * Z t)).trace -
        ((H t * Z t).trace * (H t * Z t).trace) / 2 + (t * πs) ^ 2) / 2 +
        t ^ 2 / 2 * gradPair (L t) a := by
  funext t
  simp only [kineticRay, mul_assoc, pow_two]
  ring

theorem kineticRay_analytic {H Z L : ℝ → Mat3} {w : ℝ → ℝ} (πs : ℝ) (a : Axis → ℝ)
    (hH : RayMat H) (hZ : RayMat Z) (hL : RayMat L) (hw : AnalyticAt ℝ w 0) :
    AnalyticAt ℝ (kineticRay H Z L w πs a) 0 := by
  rw [kineticRay_eq]
  have hA := hH.mul hZ
  have hT := hA.trace
  have hP := ((hA.mul hA).trace.sub ((hT.mul hT).div_const (c := 2))).add (scalar_square_analytic πs)
  exact ((hw.mul hP).div_const).add (quadratic_analytic.mul (gradPair_analytic hL a))

theorem kineticRay_coeffs {H Z L : ℝ → Mat3} {w : ℝ → ℝ}
    (πs : ℝ) (a : Axis → ℝ) (Q p W D : Mat3) (U : ℝ)
    (hH : RayMat H) (hZ : RayMat Z) (hL : RayMat L) (hw : AnalyticAt ℝ w 0)
    (hH₀ : H 0 = 1) (hH₁ : matCoeff 1 H = Q) (hH₂ : matCoeff 2 H = U • (1 : Mat3))
    (hZ₀ : Z 0 = 0) (hZ₁ : matCoeff 1 Z = p) (hZ₂ : matCoeff 2 Z = W)
    (hZ₃ : matCoeff 3 Z = D) (hp : p.trace = 0) (hW : W.trace = 0)
    (hL₀ : L 0 = 1) (hL₁ : matCoeff 1 L = -Q)
    (hL₂ : matCoeff 2 L = Q * Q + (U / 2 - (Q * Q).trace / 4) • (1 : Mat3))
    (hw₀ : w 0 = 1) (hw₁ : rayCoeff 1 w = 0)
    (hw₂ : rayCoeff 2 w = (Q * Q).trace / 4 - 3 * U / 2) :
    rayCoeff 0 (kineticRay H Z L w πs a) = 0 ∧
    rayCoeff 1 (kineticRay H Z L w πs a) = 0 ∧
    rayCoeff 2 (kineticRay H Z L w πs a) = ((p * p).trace + πs ^ 2 + ∑ i, (a i) ^ 2) / 2 ∧
    rayCoeff 3 (kineticRay H Z L w πs a) = (p * W).trace + (Q * p * p).trace - gradPair Q a / 2 ∧
    rayCoeff 4 (kineticRay H Z L w πs a) =
      (p * D).trace + (W * W).trace / 2 + (Q * (p * W + W * p)).trace +
        (Q * p * Q * p).trace / 2 - (Q * p).trace ^ 2 / 4 +
        (Q * Q).trace / 8 * ((p * p).trace + πs ^ 2 - ∑ i, (a i) ^ 2) +
        gradPair (Q * Q) a / 2 + U * ((p * p).trace - 3 * πs ^ 2 + ∑ i, (a i) ^ 2) / 4 := by
  let A : ℝ → Mat3 := fun t => H t * Z t
  have hA : RayMat A := hH.mul hZ
  have hA₀ : A 0 = 0 := by simp only [A, hZ₀, mul_zero]
  have hA₁ : matCoeff 1 A = p := by
    dsimp only [A]
    rw [hH.coeff_mul hZ 1]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hH₀, hZ₀, hZ₁]
  have hA₂ : matCoeff 2 A = W + Q * p := by
    dsimp only [A]
    rw [hH.coeff_mul hZ 2]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hH₀, hH₁, hZ₀, hZ₁, hZ₂]
  have hA₃ : matCoeff 3 A = D + Q * W + U • p := by
    dsimp only [A]
    rw [hH.coeff_mul hZ 3]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hH₀, hH₁, hH₂, hZ₀, hZ₁, hZ₂, hZ₃,
      smul_mul_assoc]
  let momentumSquare : ℝ → ℝ := fun t => (A t * A t).trace
  let momentumTrace : ℝ → ℝ := fun t => (A t).trace
  let scalarSquare : ℝ → ℝ := fun t => (t * πs) ^ 2
  let unweighted : ℝ → ℝ := fun t =>
    momentumSquare t - momentumTrace t * momentumTrace t / 2 + scalarSquare t
  have hTrace : AnalyticAt ℝ momentumTrace 0 := hA.trace
  have hMom : AnalyticAt ℝ momentumSquare 0 := (hA.mul hA).trace
  have hCore : AnalyticAt ℝ unweighted 0 :=
    (hMom.sub (hTrace.mul hTrace).div_const).add (scalar_square_analytic πs)

  have hMomCoeff (n : ℕ) : rayCoeff n momentumSquare =
      (∑ i ∈ Finset.range (n + 1), matCoeff i A * matCoeff (n - i) A).trace := by
    rw [show momentumSquare = (fun t => (A t * A t).trace) from rfl,
      (hA.mul hA).coeff_trace, hA.coeff_mul hA]
  have hTrace₀ : momentumTrace 0 = 0 := by simp only [momentumTrace, hA₀, trace_zero]
  have hTrace₁ : rayCoeff 1 momentumTrace = 0 := by
    change rayCoeff 1 (fun t => (A t).trace) = 0
    rw [hA.coeff_trace, hA₁, hp]
  have hTrace₂ : rayCoeff 2 momentumTrace = (Q * p).trace := by
    change rayCoeff 2 (fun t => (A t).trace) = _
    rw [hA.coeff_trace, hA₂, trace_add, hW, zero_add]
  have hCoreCoeff (n : ℕ) : rayCoeff n unweighted =
      rayCoeff n momentumSquare - rayCoeff n (fun t => momentumTrace t * momentumTrace t) / 2 +
        (if n = 2 then πs ^ 2 else 0) := by
    have hscalar : scalarSquare = (fun t : ℝ => πs ^ 2 * t ^ 2) :=
      funext fun t => by simp [scalarSquare, mul_pow, mul_comm]
    dsimp only [unweighted]
    have hdiv : AnalyticAt ℝ (fun t => momentumTrace t * momentumTrace t / 2) 0 :=
      (hTrace.mul hTrace).div_const
    have hdiff : AnalyticAt ℝ (fun t => momentumSquare t - momentumTrace t * momentumTrace t / 2) 0 :=
      hMom.sub hdiv
    have hS : AnalyticAt ℝ scalarSquare 0 := scalar_square_analytic πs
    rw [rayCoeff_add n hdiff hS, rayCoeff_sub n hMom hdiv, rayCoeff_div,
      hscalar, rayCoeff_scale, rayCoeff_monomial]
    split <;> simp
  have hCore₀ : unweighted 0 = 0 := by
    rw [← rayCoeff_zero unweighted, hCoreCoeff, hMomCoeff, rayCoeff_zero]
    simp [matCoeff_zero, hA₀, hTrace₀]
  have hCore₁ : rayCoeff 1 unweighted = 0 := by
    rw [hCoreCoeff, hMomCoeff, rayCoeff_mul 1 hTrace hTrace]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hA₀, rayCoeff_zero, hTrace₀]
  have hCore₂ : rayCoeff 2 unweighted = (p * p).trace + πs ^ 2 := by
    rw [hCoreCoeff, hMomCoeff, rayCoeff_mul_two hTrace hTrace]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hA₀, hA₁, hTrace₀, hTrace₁]
  have hCore₃ : rayCoeff 3 unweighted = 2 * ((p * W).trace + (Q * p * p).trace) := by
    rw [hCoreCoeff, hMomCoeff, rayCoeff_mul_three hTrace hTrace]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hA₀, hA₁, hA₂, hTrace₀, hTrace₁]
    simp only [mul_add, add_mul, trace_add, trace_mul_comm p (Q * p), trace_mul_comm W p]
    ring
  have hCore₄ : rayCoeff 4 unweighted =
      2 * (p * D).trace + (W * W).trace + 2 * (Q * (p * W + W * p)).trace +
        (Q * p * Q * p).trace + 2 * U * (p * p).trace - (Q * p).trace ^ 2 / 2 := by
    have h₁ : (p * (Q * W)).trace = (Q * (W * p)).trace := by rw [trace_mul_comm p (Q * W), mul_assoc]
    have h₂ : (W * (Q * p)).trace = (Q * (p * W)).trace := by rw [trace_mul_comm W (Q * p), mul_assoc]
    rw [hCoreCoeff, hMomCoeff, rayCoeff_mul_four hTrace hTrace]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hA₀, hA₁, hA₂, hA₃, hTrace₀, hTrace₁, hTrace₂]
    simp only [mul_add, add_mul, trace_add, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul,
      trace_mul_comm D p, h₁, h₂, mul_assoc]
    ring

  have hCoeff (n : ℕ) : rayCoeff n (kineticRay H Z L w πs a) =
      rayCoeff n (fun t => w t * unweighted t) / 2 +
        if 2 ≤ n then rayCoeff (n - 2) (fun t => gradPair (L t) a) / 2 else 0 := by
    rw [kineticRay_eq]
    change rayCoeff n (fun t => w t * unweighted t / 2 + t ^ 2 / 2 * gradPair (L t) a) = _
    have hdiv : AnalyticAt ℝ (fun t => w t * unweighted t / 2) 0 := (hw.mul hCore).div_const
    have hgrad : AnalyticAt ℝ (fun t : ℝ => t ^ 2 / 2 * gradPair (L t) a) 0 :=
      quadratic_analytic.mul (gradPair_analytic hL a)
    rw [rayCoeff_add n hdiv hgrad, rayCoeff_div, rayCoeff_quadratic_mul (gradPair_analytic hL a)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hCoeff, rayCoeff_zero]
    simp [hCore₀]
  · rw [hCoeff, rayCoeff_mul 1 hw hCore]
    norm_num [Finset.sum_range_succ, rayCoeff_zero, hCore₀, hCore₁]
  · rw [hCoeff, rayCoeff_mul_two hw hCore]
    norm_num [hw₀, hw₁, hCore₀, hCore₁, hCore₂, rayCoeff_gradPair hL a, matCoeff_zero, hL₀, gradPair_one]
    ring
  · rw [hCoeff, rayCoeff_mul_three hw hCore]
    norm_num [hw₀, hw₁, hCore₀, hCore₁, hCore₃, rayCoeff_gradPair hL a, hL₁, gradPair_neg]
    ring
  · rw [hCoeff, rayCoeff_mul_four hw hCore]
    norm_num [hw₀, hw₁, hw₂, hCore₀, hCore₁, hCore₂, hCore₄, rayCoeff_gradPair hL a, hL₂,
      gradPair_add, gradPair_smul, gradPair_one]
    ring

end QG.Geometry
