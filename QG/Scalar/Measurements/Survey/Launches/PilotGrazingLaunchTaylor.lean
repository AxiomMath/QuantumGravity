import QG.ScalarModel.Observables
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Taylor

/-! Uniform polynomial expansion of a smooth compact launch coefficient. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel Set
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev launchTaylorBasis := EuclideanSpace.basisFun (Fin 3) ℝ

private def launchTaylorMonomial {j : ℕ} (v : Fin j → Fin 3) : Fin 3 →₀ ℕ :=
  ∑ r : Fin j, Finsupp.single (v r) 1

private def launchTaylorCoefficient (a : Space3 → ℂ) (y : Space3) (j : ℕ)
    (v : Fin j → Fin 3) : ℂ :=
  (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y (fun r => launchTaylorBasis (v r))

private def launchTaylorPolynomial (a : Space3 → ℂ) (y : Space3) (j : ℕ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ v : Fin j → Fin 3,
    MvPolynomial.monomial (launchTaylorMonomial v) (launchTaylorCoefficient a y j v)

private theorem launchTaylorPolynomial_zero (a : Space3 → ℂ) (y : Space3) :
    launchTaylorPolynomial a y 0 = MvPolynomial.C (a y) := by
  simp [launchTaylorPolynomial, launchTaylorMonomial, launchTaylorCoefficient]

private theorem launchTaylorPolynomial_degree (a : Space3 → ℂ) (y : Space3) (j : ℕ) :
    (launchTaylorPolynomial a y j).totalDegree ≤ j := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro v _
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [launchTaylorMonomial, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

private theorem launchTaylorPolynomial_coeff (a : Space3 → ℂ) (y : Space3) (j : ℕ)
    (m : Fin 3 →₀ ℕ) {B : ℝ} (hB : 0 ≤ B) (hD : ‖iteratedFDeriv ℝ j a y‖ ≤ B) :
    ‖AddMonoidAlgebra.coeff (launchTaylorPolynomial a y j) m‖ ≤ (3 : ℝ)^j * B := by
  have hFact : 1 ≤ (j.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos j)
  have hWord (v : Fin j → Fin 3) : ‖launchTaylorCoefficient a y j v‖ ≤ B := by
    rw [launchTaylorCoefficient, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (j.factorial : ℝ)⁻¹ *
          (‖iteratedFDeriv ℝ j a y‖ * ∏ r, ‖launchTaylorBasis (v r)‖) :=
        mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j a y).le_opNorm _) (by positivity)
      _ = (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j a y‖ := by simp
      _ ≤ ‖iteratedFDeriv ℝ j a y‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hFact)
      _ ≤ B := hD
  rw [launchTaylorPolynomial, MvPolynomial.coeff_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v : Fin j → Fin 3, B := by
      apply Finset.sum_le_sum
      intro v _
      rw [MvPolynomial.coeff_monomial]
      split
      · exact hWord v
      · simpa only [norm_zero] using hB
    _ = (3 : ℝ)^j * B := by
      simp [nsmul_eq_mul]

private theorem launchTaylorPolynomial_eval (a : Space3 → ℂ) (y X : Space3) (j : ℕ) :
    MvPolynomial.eval (fun i => (X i : ℂ)) (launchTaylorPolynomial a y j) =
      (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y (fun _ => X) := by
  let D := ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j a y).toMultilinearMap
  change _ = D (fun _ => X)
  have hExpand : (fun _ : Fin j => X) = fun _ => ∑ i, X i • launchTaylorBasis i :=
    funext fun _ => (launchTaylorBasis.sum_repr X).symm
  rw [launchTaylorPolynomial, map_sum, hExpand, D.map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D.map_smul_univ]
  change MvPolynomial.eval (fun i => (X i : ℂ))
    (MvPolynomial.monomial (launchTaylorMonomial v) (launchTaylorCoefficient a y j v)) =
      (∏ r, X (v r)) • launchTaylorCoefficient a y j v
  rw [MvPolynomial.eval_monomial, launchTaylorMonomial,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Complex.real_smul, Complex.ofReal_prod]
  simp [Finsupp.prod_single_index, mul_comm]

private theorem launchTaylor_line (a : Space3 → ℂ) (ha : ContDiff ℝ ∞ a)
    (j : ℕ) (y v : Space3) (t : ℝ) :
    iteratedDeriv j (fun u : ℝ => a (y + u • v)) t =
      iteratedFDeriv ℝ j a (y + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] Space3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hShift : ContDiff ℝ ∞ (fun x => a (y + x)) :=
    ha.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv j ((fun x => a (y + x)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hShift t (by simp),
    iteratedFDeriv_comp_add_left]
  simp [L]

/-- A common constant controls all Taylor coefficients and the remainder
over every centre and every nonnegative displacement scale. -/
theorem pilotGrazingLaunchTaylor (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∃ P : Space3 → ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ y, P y 0 = MvPolynomial.C (a y)) ∧
      (∀ y j, j ≤ k → (P y j).totalDegree ≤ j ∧
        ∀ m, ‖AddMonoidAlgebra.coeff (P y j) m‖ ≤ K) ∧
      ∀ y X : Space3, ∀ d : ℝ, 0 ≤ d →
        ‖a (y + d • X) - ∑ j ∈ Finset.range (k+1),
          (d : ℂ)^j * MvPolynomial.eval (fun i => (X i : ℂ)) (P y j)‖ ≤
            K * (d * ‖X‖)^(k+1) := by
  obtain ⟨B, hB, hDeriv⟩ := hc.exists_bound_iteratedFDeriv ha (k+1)
  let K := 1 + B + (3 : ℝ)^k * B
  have hBK : B ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (by positivity : 0 ≤ (3 : ℝ)^k) hB]
  have hCK : (3 : ℝ)^k * B ≤ K := by
    dsimp [K]
    linarith
  refine ⟨K, ?_, launchTaylorPolynomial a, launchTaylorPolynomial_zero a, ?_, ?_⟩
  · dsimp [K]
    linarith [mul_nonneg (by positivity : 0 ≤ (3 : ℝ)^k) hB]
  · intro y j hj
    refine ⟨launchTaylorPolynomial_degree a y j, fun m => ?_⟩
    calc
      _ ≤ (3 : ℝ)^j * B :=
        launchTaylorPolynomial_coeff a y j m hB (hDeriv j (hj.trans (Nat.le_succ k)) y)
      _ ≤ (3 : ℝ)^k * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB
      _ ≤ K := hCK
  · intro y X d hd
    let v := d • X
    let g := fun t : ℝ => a (y + t • v)
    have hg : ContDiff ℝ ∞ g :=
      ha.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hLine (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        iteratedDerivWithin j g (Icc 0 1) t =
          iteratedFDeriv ℝ j a (y + t • v) (fun _ => v) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.of_le (by simp)).contDiffAt ht]
      exact launchTaylor_line a ha j y v t
    have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin (k+1) g (Icc 0 1) t‖ ≤ B * ‖v‖^(k+1) := by
      rw [hLine (k+1) t ht]
      refine ((iteratedFDeriv ℝ (k+1) a (y + t • v)).le_opNorm _).trans ?_
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        mul_le_mul_of_nonneg_right (hDeriv (k+1) le_rfl (y+t • v)) (pow_nonneg (norm_nonneg v) (k+1))
    have hTaylor : taylorWithinEval g k (Icc 0 1) 0 1 =
        ∑ j ∈ Finset.range (k+1), (d : ℂ)^j *
          MvPolynomial.eval (fun i => (X i : ℂ)) (launchTaylorPolynomial a y j) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hLine j 0 ⟨le_rfl, zero_le_one⟩, launchTaylorPolynomial_eval]
      simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero, v]
      rw [ContinuousMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.real_smul,
        Complex.ofReal_pow]
      ring
    have hRem := taylor_mean_remainder_bound (n := k) zero_le_one
      (hg.of_le (by simp)).contDiffOn (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hD
    rw [hTaylor] at hRem
    simp only [g, one_smul, sub_zero, one_pow, mul_one] at hRem
    have hNorm : ‖v‖ = d * ‖X‖ := by
      simp [v, norm_smul, Real.norm_of_nonneg hd]
    rw [hNorm] at hRem
    refine hRem.trans ((div_le_self (by positivity) ?_).trans ?_)
    · exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
    · exact mul_le_mul_of_nonneg_right hBK (pow_nonneg (mul_nonneg hd (norm_nonneg _)) _)

end QG.Scalar.Measurements.Stations
