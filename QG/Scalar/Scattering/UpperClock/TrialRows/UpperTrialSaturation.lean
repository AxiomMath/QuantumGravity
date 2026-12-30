import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Bounded saturation polynomials with exact jets at zero. -/

noncomputable section
open Set Polynomial
open scoped Polynomial ENat

namespace QG.Scalar.Scattering

private def trialPrimitive (q : ℝ[X]) : ℝ[X] :=
  q.sum fun k a => monomial (k+1) (a / (k+1 : ℕ))

private theorem trialPrimitive_zero (q : ℝ[X]) : (trialPrimitive q).eval 0 = 0 := by
  simp [trialPrimitive, Polynomial.sum_def, eval_finsetSum, eval_monomial, zero_pow (Nat.succ_ne_zero _)]

private theorem trialPrimitive_derivative (q : ℝ[X]) : (trialPrimitive q).derivative = q := by
  calc
    _ = q.sum (fun k a => monomial k a) := by
      simp only [trialPrimitive, Polynomial.sum_def, Polynomial.derivative_sum, derivative_monomial_succ]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      push_cast
      exact div_mul_cancel₀ _ (by positivity)
    _ = q := q.sum_monomial_eq

private theorem exists_trialPolynomialJets (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (η : ℝ) (hη : 0 < η) :
    ∃ p : ℝ[X], ∀ i ≤ n, iteratedDeriv i p.eval 0 = iteratedDeriv i f 0 ∧
      ∀ x ∈ Icc (-C) C, |iteratedDeriv i p.eval x - iteratedDeriv i f x| ≤ η := by
  induction n generalizing f η with
  | zero =>
    obtain ⟨q, hq⟩ :=
      exists_polynomial_near_of_continuousOn (-C) C f hf.continuous.continuousOn (η/2) (half_pos hη)
    refine ⟨q + Polynomial.C (f 0 - q.eval 0), ?_⟩
    intro i hi
    have hi' : i = 0 := by omega
    subst i
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    constructor
    · simp
    · intro x hx
      have h0 : (0 : ℝ) ∈ Icc (-C) C := ⟨neg_nonpos.mpr hC,hC⟩
      rw [eval_add, eval_C, show q.eval x + (f 0 - q.eval 0) - f x =
        (q.eval x - f x) - (q.eval 0 - f 0) by ring]
      exact (abs_sub _ _).trans (by linarith [hq x hx, hq 0 h0])
  | succ n ih =>
    have hC' : 0 < 1+C := by linarith
    have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
      apply ContDiff.deriv'
      simpa only [ENat.coe_top_add_one] using hf
    obtain ⟨q, hq⟩ := ih (deriv f) hd (η/(1+C)) (div_pos hη hC')
    let p := Polynomial.C (f 0) + trialPrimitive q
    have hp₀ : p.eval 0 = f 0 := by simp [p, trialPrimitive_zero]
    have hp' : deriv p.eval = q.eval := by
      funext x
      rw [Polynomial.deriv]
      simp [p, trialPrimitive_derivative]
    refine ⟨p, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [iteratedDeriv_zero]
      refine ⟨hp₀, ?_⟩
      intro x hx
      let g (t : ℝ) := p.eval t - f t
      have hdf : Differentiable ℝ f := hf.differentiable (by simp)
      have hg : Differentiable ℝ g := p.differentiable.sub hdf
      have hgd (t : ℝ) : deriv g t = q.eval t - deriv f t := by
        change deriv ((fun x => p.eval x) - f) t = _
        rw [deriv_sub (p.differentiable t) (hdf t)]
        exact congrArg (fun a => a t - deriv f t) hp'
      have hb (t : ℝ) (ht : t ∈ Icc (-C) C) : ‖deriv g t‖ ≤ η/(1+C) := by
        rw [hgd, Real.norm_eq_abs]
        simpa only [iteratedDeriv_zero] using (hq 0 (Nat.zero_le n)).2 t ht
      have h0 : (0 : ℝ) ∈ Icc (-C) C := ⟨neg_nonpos.mpr hC,hC⟩
      have hm := (convex_Icc (-C) C).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hg t) hb h0 hx
      have hg0 : g 0 = 0 := by simp [g, hp₀]
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by positivity)).trans
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hC']; nlinarith))
    | succ i =>
      have hi' : i ≤ n := Nat.le_of_succ_le_succ hi
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hp']
      exact ⟨(hq i hi').1, fun x hx => (hq i hi').2 x hx |>.trans
        ((div_le_iff₀ hC').mpr (by nlinarith))⟩

private def trialSmoothSaturation (A x : ℝ) : ℝ :=
  x * Real.smoothTransition (((3*A/2)^2 - x^2) / ((3*A/2)^2 - (5*A/4)^2))

private theorem trialSmoothSaturation_smooth (A : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trialSmoothSaturation A) := by
  unfold trialSmoothSaturation
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem trialSmoothSaturation_identity {A : ℝ} (hA : 0 < A) :
    (Ioo (-(5*A/4)) (5*A/4)).EqOn (trialSmoothSaturation A) id := by
  intro x hx
  have hd : 0 < (3*A/2)^2 - (5*A/4)^2 := by nlinarith
  have hx' : |x| ≤ 5*A/4 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx' 2
  rw [sq_abs] at hs
  have h : 1 ≤ ((3*A/2)^2 - x^2) / ((3*A/2)^2 - (5*A/4)^2) :=
    (le_div_iff₀ hd).mpr (by linarith)
  simp only [trialSmoothSaturation, Real.smoothTransition.one_of_one_le h, mul_one, id_eq]

private theorem trialSmoothSaturation_bound {A : ℝ} (hA : 0 < A) (x : ℝ) :
    |trialSmoothSaturation A x| ≤ 3*A/2 := by
  let u := ((3*A/2)^2 - x^2) / ((3*A/2)^2 - (5*A/4)^2)
  have hd : 0 < (3*A/2)^2 - (5*A/4)^2 := by nlinarith
  change |x * Real.smoothTransition u| ≤ _
  by_cases hx : |x| ≤ 3*A/2
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hx
  · have hs := pow_le_pow_left₀ (show 0 ≤ 3*A/2 by positivity) (le_of_not_ge hx) 2
    rw [sq_abs] at hs
    have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [Real.smoothTransition.zero_of_nonpos hu, mul_zero, abs_zero]
    positivity

/-- The scalar saturation used before applying polynomial functional
calculus to the compressed shell. Its polynomial agrees at zero, is
uniformly bounded on the complete spectral interval, and approximates
the identity through the specified derivative order on the inner interval. -/
theorem exists_trialSaturation {A C η : ℝ} (hA : 0 < A) (hAC : A ≤ C) (hη : 0 < η)
    (n : ℕ) :
    ∃ p : ℝ[X], p.eval 0 = 0 ∧ (∀ x ∈ Icc (-C) C, |p.eval x| ≤ 2*A) ∧
      ∀ i ≤ n, ∀ x ∈ Icc (-A) A, |iteratedDeriv i p.eval x - iteratedDeriv i id x| ≤ η := by
  have hmin : 0 < min η (A/2) := lt_min hη (half_pos hA)
  obtain ⟨p, hp⟩ := exists_trialPolynomialJets n C (hA.le.trans hAC) (trialSmoothSaturation A)
    (trialSmoothSaturation_smooth A) _ hmin
  have hp₀ := (hp 0 (Nat.zero_le n)).1
  simp only [iteratedDeriv_zero, trialSmoothSaturation, zero_mul] at hp₀
  refine ⟨p, hp₀, ?_, ?_⟩
  · intro x hx
    have hb := ((hp 0 (Nat.zero_le n)).2 x hx).trans (min_le_right _ _)
    simp only [iteratedDeriv_zero] at hb
    calc
      |p.eval x| = |p.eval x - trialSmoothSaturation A x + trialSmoothSaturation A x| := by ring_nf
      _ ≤ |p.eval x - trialSmoothSaturation A x| + |trialSmoothSaturation A x| := abs_add_le _ _
      _ ≤ _ := by linarith [trialSmoothSaturation_bound hA x]
  · intro i hi x hx
    have he (j : ℕ) : (Ioo (-(5*A/4)) (5*A/4)).EqOn
        (iteratedDeriv j (trialSmoothSaturation A)) (iteratedDeriv j id) := by
      induction j with
      | zero => simpa only [iteratedDeriv_zero] using trialSmoothSaturation_identity hA
      | succ j ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        exact ih.deriv isOpen_Ioo
    have hx' : x ∈ Ioo (-(5*A/4)) (5*A/4) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← he i hx']
    exact ((hp i hi).2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (min_le_left _ _)

end QG.Scalar.Scattering
