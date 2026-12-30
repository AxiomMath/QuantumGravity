import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianOperator
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Coordinate and time derivatives of evaluated grazing Gaussian polynomials. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 550000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pilotGrazingEval (Z : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ :=
  let y (i : ι) := (x i : ℂ)
  Complex.exp (Complex.I * eval y (pilotGrazingQuadratic Z 1)) * eval y p

omit [Fintype ι] [DecidableEq ι] in
private theorem grazingEval_smul (y : ι → ℂ) (a : ℂ) (p : MvPolynomial ι ℂ) :
    eval y (a • p) = a * eval y p := by
  rw [smul_eq_C_mul, map_mul, eval_C]

omit [Fintype ι] in
private def grazingEvalLine (x : ι → ℝ) (j : ι) (u : ℝ) (i : ι) : ℂ :=
  ((x + u • Pi.single j (1 : ℝ) : ι → ℝ) i : ℝ)

omit [Fintype ι] in
private theorem grazingEvalLine_zero (x : ι → ℝ) (j : ι) :
    grazingEvalLine x j 0 = fun i => (x i : ℂ) := by
  funext i
  simp [grazingEvalLine]

omit [Fintype ι] in
private theorem grazingEval_line (p : MvPolynomial ι ℂ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun u : ℝ => eval (grazingEvalLine x j u) p)
      (eval (fun i => (x i : ℂ)) (pderiv j p)) 0 := by
  have hX (i : ι) :
      HasDerivAt (fun u : ℝ => eval (grazingEvalLine x j u) (X i : MvPolynomial ι ℂ))
        (eval (fun k => (x k : ℂ)) (pderiv j (X i : MvPolynomial ι ℂ))) 0 := by
    by_cases h : i = j
    · subst i
      have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      simpa [grazingEvalLine] using hu.const_add (x j : ℂ)
    · simpa [grazingEvalLine, Pi.single_apply, h] using hasDerivAt_const (0 : ℝ) (x i : ℂ)
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, map_add, pderiv_mul]
    have h := hp.mul (hX i)
    rwa [grazingEvalLine_zero] at h

private theorem grazingEval_quadratic_pderiv (Z : Matrix ι ι ℂ) (hZ : Zᵀ = Z) (j : ι) :
    pderiv j (pilotGrazingQuadratic Z 1) = ∑ k, Z j k • (X k : MvPolynomial ι ℂ) := by
  let r : MvPolynomial ι ℂ := ∑ k, Z j k • X k
  have hLeft : (∑ i, ∑ k, Z i k • (pderiv j (X i : MvPolynomial ι ℂ) * X k)) = r := by
    rw [Finset.sum_eq_single j]
    · simp [r]
    · intro i _ hi
      simp [hi]
    · simp
  have hSym (i : ι) : Z i j = Z j i := congrArg (fun M => M j i) hZ
  have hRight : (∑ i, ∑ k, Z i k • (X i * pderiv j (X k : MvPolynomial ι ℂ))) = r := by
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp [r, hSym]
    · intro k _ hk
      simp [hk]
    · simp
  simp only [pilotGrazingQuadratic, mul_one, Derivation.map_smul, map_sum, pderiv_mul,
    smul_add, Finset.sum_add_distrib, hLeft, hRight]
  change (1/2 : ℂ) • r + (1/2 : ℂ) • r = r
  rw [← add_smul, show (1/2 : ℂ) + 1/2 = 1 by norm_num, one_smul]

omit [DecidableEq ι] in
private theorem grazingEval_quadratic (Z : Matrix ι ι ℂ) (y : ι → ℂ)
    (p : MvPolynomial ι ℂ) :
    eval y (pilotGrazingQuadratic Z p) =
      ((1/2 : ℂ) * ∑ i, ∑ k, Z i k * (y i * y k)) * eval y p := by
  rw [mul_assoc]
  simp only [pilotGrazingQuadratic, grazingEval_smul, map_sum, map_mul, eval_X,
    Finset.sum_mul, mul_assoc]

/-- Differentiating along a real coordinate line gives the conjugated momentum. -/
theorem pilotGrazingEval_space (Z : Matrix ι ι ℂ) (hZ : Zᵀ = Z)
    (p : MvPolynomial ι ℂ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun u : ℝ => pilotGrazingEval Z p (x + u • Pi.single j 1))
      (Complex.I * pilotGrazingEval Z (pilotGrazingD Z j p) x) 0 := by
  let y (i : ι) := (x i : ℂ)
  let L := grazingEvalLine x j
  let r := ∑ k, Z j k • (X k : MvPolynomial ι ℂ)
  have hPhase :
      HasDerivAt (fun u : ℝ => eval (L u) (pilotGrazingQuadratic Z 1)) (eval y r) 0 := by
    simpa only [grazingEval_quadratic_pderiv Z hZ j, r] using
      grazingEval_line (pilotGrazingQuadratic Z 1) x j
  have hP : HasDerivAt (fun u : ℝ => eval (L u) p) (eval y (pderiv j p)) 0 :=
    grazingEval_line p x j
  have h := (hPhase.const_mul Complex.I).cexp.mul hP
  change HasDerivAt (fun u : ℝ =>
    Complex.exp (Complex.I * eval (L u) (pilotGrazingQuadratic Z 1)) * eval (L u) p) _ 0
  apply h.congr_deriv
  simp only [L, grazingEvalLine_zero, pilotGrazingEval, pilotGrazingD,
    map_add, map_mul, grazingEval_smul]
  change Complex.exp (Complex.I * eval y (pilotGrazingQuadratic Z 1)) *
      (Complex.I * eval y r) * eval y p +
      Complex.exp (Complex.I * eval y (pilotGrazingQuadratic Z 1)) * eval y (pderiv j p) =
    Complex.I * (Complex.exp (Complex.I * eval y (pilotGrazingQuadratic Z 1)) *
      ((-Complex.I) * eval y (pderiv j p) + eval y r * eval y p))
  linear_combination
    (Complex.exp (Complex.I * eval y (pilotGrazingQuadratic Z 1)) * eval y (pderiv j p)) *
      (Complex.I_mul_I : Complex.I * Complex.I = -1)

omit [DecidableEq ι] in
private theorem grazingEval_time_phase {Z : ℝ → Matrix ι ι ℂ} {t : ℝ} {V : Matrix ι ι ℂ}
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) t) (y : ι → ℂ) :
    HasDerivAt (fun s => eval y (pilotGrazingQuadratic (Z s) 1))
      (eval y (pilotGrazingQuadratic V 1)) t := by
  simp only [grazingEval_quadratic, map_one, mul_one]
  exact (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hZ i j).mul_const (y i * y j)).const_mul (1/2 : ℂ)

omit [DecidableEq ι] in
private theorem grazingEval_time_factor {p : ℝ → MvPolynomial ι ℂ} {t : ℝ}
    {q : MvPolynomial ι ℂ} {n : ℕ} (hp : ∀ s, (p s).totalDegree ≤ n)
    (hd : ∀ m, HasDerivAt (fun s => coeff m (p s)) (coeff m q) t) (y : ι → ℂ) :
    HasDerivAt (fun s => eval y (p s)) (eval y q) t := by
  classical
  let M : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := ι) n).toFinset
  have hM (m : ι →₀ ℕ) : m ∈ M ↔ m.degree ≤ n := Set.Finite.mem_toFinset _
  have hSupport (s : ℝ) : (p s).support ⊆ M := fun m hm =>
    (hM m).2 ((le_totalDegree hm).trans (hp s))
  have hSupportQ : q.support ⊆ M := by
    intro m hm
    by_contra h
    have hZero (s : ℝ) : coeff m (p s) = 0 :=
      notMem_support_iff.mp fun hs => h (hSupport s hs)
    have hz : HasDerivAt (fun s => coeff m (p s)) 0 t := by
      simpa only [hZero] using hasDerivAt_const t (0 : ℂ)
    exact (mem_support_iff.mp hm) ((hd m).unique hz)
  have hEval (P : MvPolynomial ι ℂ) (hP : P.support ⊆ M) :
      eval y P = ∑ m ∈ M, coeff m P * m.prod (fun i k => y i ^ k) := by
    conv_lhs => rw [P.as_sum, map_sum]
    simp only [eval_monomial]
    exact Finset.sum_subset hP fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]
  simp only [hEval q hSupportQ, hEval (p _) (hSupport _)]
  exact HasDerivAt.fun_sum fun m _ => (hd m).mul_const (m.prod fun i k => y i ^ k)

omit [DecidableEq ι] in
/-- A finite coefficient derivative and a dated Gaussian width give the time jet. -/
theorem pilotGrazingEval_time {Z : ℝ → Matrix ι ι ℂ} {p : ℝ → MvPolynomial ι ℂ}
    {t : ℝ} {V : Matrix ι ι ℂ} {q : MvPolynomial ι ℂ} {n : ℕ}
    (hp : ∀ s, (p s).totalDegree ≤ n)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) t)
    (hd : ∀ m, HasDerivAt (fun s => coeff m (p s)) (coeff m q) t)
    (x : ι → ℝ) :
    HasDerivAt (fun s => pilotGrazingEval (Z s) (p s) x)
      (pilotGrazingEval (Z t) (q + Complex.I • pilotGrazingQuadratic V (p t)) x) t := by
  let y (i : ι) := (x i : ℂ)
  have h := ((grazingEval_time_phase hZ y).const_mul Complex.I).cexp.mul
    (grazingEval_time_factor hp hd y)
  apply h.congr_deriv
  simp only [pilotGrazingEval, map_add, grazingEval_smul]
  change _ = Complex.exp (Complex.I * eval y (pilotGrazingQuadratic (Z t) 1)) *
    (eval y q + Complex.I * eval y (pilotGrazingQuadratic V (p t)))
  simp only [grazingEval_quadratic V y, map_one, mul_one]
  ring

end QG.Scalar.Measurements.Stations
