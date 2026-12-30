import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

/-! Time differentiation of a grazing Gaussian at a moving spatial point. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial
open scoped Matrix
open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval

set_option autoImplicit false
set_option maxHeartbeats 500000

local notation "coeff " m:arg p:arg => AddMonoidAlgebra.coeff p m

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pilotGrazingEval_moving {Z : ℝ → Matrix ι ι ℂ} {p : ℝ → MvPolynomial ι ℂ}
    {t : ℝ} {V : Matrix ι ι ℂ} {q : MvPolynomial ι ℂ} {n : ℕ}
    (hs : (Z t)ᵀ = Z t) (hp : ∀ s, (p s).totalDegree ≤ n)
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (V i j) t)
    (hd : ∀ m, HasDerivAt (fun s => coeff m (p s)) (coeff m q) t)
    {X : ℝ → ι → ℝ} {v : ι → ℝ} (hX : ∀ i, HasDerivAt (fun s => X s i) (v i) t) :
    HasDerivAt (fun s => pilotGrazingEval (Z s) (p s) (X s))
      (deriv (fun s => pilotGrazingEval (Z s) (p s) (X t)) t +
        Complex.I * ∑ i, (v i:ℂ) * pilotGrazingMomentum i (pilotGrazingEval (Z t) (p t)) (X t)) t := by
  let M : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_le n).toFinset
  let E := (ι → ι → ℂ) × (M → ℂ)
  let A (s : ℝ) : E := (Z s, fun a => coeff (a : ι →₀ ℕ) (p s))
  let A' : E := (V, fun a => coeff (a : ι →₀ ℕ) q)
  let G (z : E × (ι → ℝ)) : ℂ :=
    Complex.exp (Complex.I * ((1/2 : ℂ) * ∑ i, ∑ j,
      z.1.1 i j * (Complex.ofRealCLM (z.2 i) * Complex.ofRealCLM (z.2 j)))) *
      ∑ a : M, z.1.2 a * a.val.prod (fun i d => Complex.ofRealCLM (z.2 i) ^ d)
  have hG : Differentiable ℝ G := by
    dsimp only [G, E, Finsupp.prod]
    fun_prop
  have hEval (s : ℝ) (x : ι → ℝ) : G (A s, x) = pilotGrazingEval (Z s) (p s) x := by
    have hSupport : (p s).support ⊆ M := by
      intro a ha
      exact (Set.Finite.mem_toFinset _).2 ((le_totalDegree ha).trans (hp s))
    simp only [G, A, Complex.ofRealCLM_apply, pilotGrazingEval, grazingEval_quadratic,
      map_one, mul_one]
    congr 1
    rw [Finset.sum_coe_sort M (fun a => coeff a (p s) * a.prod (fun i d => (x i : ℂ)^d))]
    conv_rhs => rw [(p s).as_sum, map_sum]
    simp only [eval_monomial]
    exact (Finset.sum_subset hSupport fun a _ ha => by rw [notMem_support_iff.mp ha, zero_mul]).symm
  have hWidth : HasDerivAt (fun s (i j : ι) => Z s i j) (fun (i j : ι) => V i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hZ i)
  have hA : HasDerivAt A A' t :=
    hWidth.prodMk (hasDerivAt_pi.mpr fun a : M => hd a.val)
  let L := fderiv ℝ G (A t, X t)
  have hL : HasFDerivAt G L (A t, X t) := hG.differentiableAt.hasFDerivAt
  have hFixed : HasDerivAt (fun s => pilotGrazingEval (Z s) (p s) (X t)) (L (A', 0)) t := by
    simpa only [Function.comp_def, hEval] using hL.comp_hasDerivAt t
      (hA.prodMk (hasDerivAt_const t (X t)))
  have hCoord (i : ι) :
      L (0, Pi.single i 1) = Complex.I * pilotGrazingMomentum i
        (pilotGrazingEval (Z t) (p t)) (X t) := by
    have hLine : HasDerivAt (fun u : ℝ => X t + u • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (X t))
    have hLineEval : HasDerivAt
        (fun u : ℝ => pilotGrazingEval (Z t) (p t) (X t + u • Pi.single i 1))
        (L (0, Pi.single i 1)) 0 := by
      simpa only [Function.comp_def, hEval] using
        hL.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 (A t)).prodMk hLine) (by simp)
    rw [pilotGrazingMomentum_eval hs]
    exact hLineEval.unique (pilotGrazingEval_space (Z t) hs (p t) (X t) i)
  have hSpatial : L (0, v) = Complex.I * ∑ i, (v i : ℂ) *
      pilotGrazingMomentum i (pilotGrazingEval (Z t) (p t)) (X t) := by
    let J := L.comp (ContinuousLinearMap.inr ℝ E (ι → ℝ))
    have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using LinearMap.sum_single_apply (fun _ : ι => ℝ) v
    change J v = _
    conv_lhs => rw [← hv, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, show J (Pi.single i 1) = L (0, Pi.single i 1) from rfl, hCoord,
      Complex.real_smul, mul_left_comm]
  have hMain : HasDerivAt (fun s => pilotGrazingEval (Z s) (p s) (X s)) (L (A', v)) t := by
    simpa only [Function.comp_def, hEval] using hL.comp_hasDerivAt t
      (hA.prodMk (hasDerivAt_pi.mpr hX))
  rw [show ((A', v) : E × (ι → ℝ)) = (A', 0) + (0, v) by simp, map_add, ← hFixed.deriv,
    hSpatial] at hMain
  exact hMain

end QG.Scalar.Measurements.Stations
