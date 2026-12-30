import QG.Scalar.Laboratory.Controls.ScoreModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier rows for finite demodulated score profiles. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Interval
open LineDeriv

namespace QG.Scalar.Laboratory

open ScalarModel

private theorem cis_add_score (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem scoreHaar (m : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, cis ((m : ℝ) * t)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [cis, Complex.real_smul]
  · have hM : (Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have he (t : ℝ) : cis ((m : ℝ) * t) = Complex.exp ((Complex.I * (m : ℂ)) * t) := by
      simp only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
    have hπ : Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℝ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I m using 2
      push_cast
      ring
    simp only [he, integral_exp_mul_complex hM, hm, ite_false, hπ, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, sub_self, zero_div]

private theorem cis_continuous_score : Continuous cis := by
  unfold cis
  fun_prop

private theorem scoreHaar_pair (m l : ℤ) (a : ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, cis (-(l : ℝ) * t) * (cis ((m : ℝ) * t) * a)) =
      (if m = l then ((2 * Real.pi : ℝ) : ℂ) * a else 0) := by
  simp_rw [← mul_assoc, ← cis_add_score, ← add_mul,
    show -(l : ℝ) + m = ((m - l : ℤ) : ℝ) by push_cast; ring]
  rw [intervalIntegral.integral_mul_const, scoreHaar]
  by_cases h : m = l
  · subst m
    simp
  · simp [h, sub_ne_zero.mpr h]

/-- Fourier extraction from a finite trigonometric representation, including
coincident tones and the zero mode. -/
theorem harmonic_of_finite_transform {ι : Type*} [Fintype ι]
    (l : ℤ) (m : ι → ℤ) (F : ι → Space3 → ℂ) (q : Periodic)
    (hq : ∀ t k, transform (q t) k = ∑ i, cis ((m i : ℝ) * t) * F i k) (k : Space3) :
    harmonic q l k = ∑ i, if m i = l then F i k else 0 := by
  simp only [ScalarModel.harmonic, hq, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [scoreHaar_pair, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : m i = l
    · simp [h]
    · simp [h]
  · intro i _
    exact ((cis_continuous_score.comp (continuous_const.mul continuous_id)).mul
      ((cis_continuous_score.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).intervalIntegrable _ _

private def scoreKernel (k : Space3) (f : Test) (x : Space3) : ℂ :=
  cis (-⟪k, x⟫_ℝ) * (f x : ℂ)

private theorem scoreKernel_integrable (k : Space3) (f : Test) :
    Integrable (scoreKernel k f) := by
  have hnorm (x : Space3) : ‖scoreKernel k f x‖ = ‖f x‖ := by
    rw [scoreKernel, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
  refine f.integrable.norm.mono' ?_ (ae_of_all _ fun x => (hnorm x).le)
  unfold scoreKernel
  exact (((cis_continuous_score.comp
    (continuous_const.inner continuous_id).neg).mul
    (Complex.continuous_ofReal.comp f.continuous))).aestronglyMeasurable

private theorem scoreKernel_transform (k : Space3) (f : Test) :
    transform f k = (((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) : ℂ) * ∫ x, scoreKernel k f x := by
  simp only [scoreKernel, transform, cis, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem scoreKernel_demod (k x : Space3) (a b : ℝ) :
    cis (-⟪k,x⟫_ℝ) * cis (a - b * x 2) =
      cis a * cis (-⟪k + b • axis 2, x⟫_ℝ) := by
  rw [← cis_add_score, ← cis_add_score]
  congr 1
  simp only [inner_add_left, real_inner_smul_left, axis, EuclideanSpace.inner_single_left,
    map_one]
  ring

private theorem score_euler (s a b : ℝ) :
    ((Real.cos s * a + Real.sin s * b : ℝ) : ℂ) =
      cis s * ((a - Complex.I * b)/2) + cis (-s) * ((a + Complex.I * b)/2) := by
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.cos, Complex.sin, cis, mul_comm _ Complex.I, Complex.ofReal_neg]
  ring

/-- The positive angular tone measures the complex spatial quadrature
at the physical wavevector translated by the carrier. -/
def scorePlus (Q : ℝ) (m : ℤ) (u v : Test) (k : Space3) : ℂ :=
  let q := k + (Q * (m : ℝ)) • axis 2
  (transform u q - Complex.I * transform v q) / 2

/-- The negative angular tone measures the reflected quadrature. -/
def scoreMinus (Q : ℝ) (m : ℤ) (u v : Test) (k : Space3) : ℂ :=
  let q := k - (Q * (m : ℝ)) • axis 2
  (transform u q + Complex.I * transform v q) / 2

/-- Integrating the real score in space gives the two Fourier tones
with their opposite, exact momentum shifts. -/
theorem transform_scoreProfile {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (t : ℝ) (k : Space3) :
    transform (scoreProfile Q m u v t) k =
      ∑ i, (cis ((m i : ℝ) * t) * scorePlus Q (m i) (u i) (v i) k +
        cis (-(m i : ℝ) * t) * scoreMinus Q (m i) (u i) (v i) k) := by
  let p (i : ι) := k + (Q * (m i : ℝ)) • axis 2
  let q (i : ι) := k - (Q * (m i : ℝ)) • axis 2
  let P (i : ι) (x : Space3) := cis ((m i : ℝ) * t) *
    ((scoreKernel (p i) (u i) x - Complex.I * scoreKernel (p i) (v i) x) / 2)
  let N (i : ι) (x : Space3) := cis (-(m i : ℝ) * t) *
    ((scoreKernel (q i) (u i) x + Complex.I * scoreKernel (q i) (v i) x) / 2)
  have hP₀ (i : ι) : Integrable (fun x =>
      scoreKernel (p i) (u i) x - Complex.I * scoreKernel (p i) (v i) x) :=
    (scoreKernel_integrable _ _).sub ((scoreKernel_integrable _ _).const_mul _)
  have hN₀ (i : ι) : Integrable (fun x =>
      scoreKernel (q i) (u i) x + Complex.I * scoreKernel (q i) (v i) x) :=
    (scoreKernel_integrable _ _).add ((scoreKernel_integrable _ _).const_mul _)
  have hP (i : ι) : Integrable (P i) := ((hP₀ i).div_const _).const_mul _
  have hN (i : ι) : Integrable (N i) := ((hN₀ i).div_const _).const_mul _
  have hkernel (x : Space3) :
      Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * (scoreProfile Q m u v t x : ℂ) =
        ∑ i, (P i x + N i x) := by
    rw [scoreProfile_apply, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [score_euler, mul_add, show Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) = cis (-⟪k,x⟫_ℝ) by
      simp only [cis, Complex.ofReal_neg, mul_neg, neg_mul], ← mul_assoc, ← mul_assoc]
    rw [show (m i : ℝ) * (t - Q * x 2) = (m i : ℝ) * t - (Q * (m i : ℝ)) * x 2 by ring,
      scoreKernel_demod, show -((m i : ℝ) * t - (Q * (m i : ℝ)) * x 2) =
        -(m i : ℝ) * t - (-(Q * (m i : ℝ))) * x 2 by ring, scoreKernel_demod]
    simp only [P, N, p, q, scoreKernel, neg_smul, sub_eq_add_neg]
    ring
  rw [transform]
  simp only [hkernel]
  have hsum : (∫ x, ∑ i, (P i x + N i x)) = ∑ i, ∫ x, P i x + N i x := by
    exact integral_finsetSum Finset.univ (fun i _ => (hP i).add (hN i))
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (hP i) (hN i)]
  simp only [P, N, integral_const_mul, integral_div, integral_sub (scoreKernel_integrable _ _)
    ((scoreKernel_integrable _ _).const_mul _),
    integral_add (scoreKernel_integrable _ _) ((scoreKernel_integrable _ _).const_mul _),
    scorePlus, scoreMinus, scoreKernel_transform]
  dsimp only [p, q]
  ring

/-- Exact harmonic extraction. At zero angle frequency both quadratures
are combined without splitting an occupation or changing its weight. -/
theorem harmonic_scoreProfile {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (l : ℤ) (k : Space3) :
    harmonic (scoreProfile Q m u v) l k =
      (∑ i, if m i = l then scorePlus Q (m i) (u i) (v i) k else 0) +
      (∑ i, if -m i = l then scoreMinus Q (m i) (u i) (v i) k else 0) := by
  let M : ι ⊕ ι → ℤ := Sum.elim m (fun i => -m i)
  let F : ι ⊕ ι → Space3 → ℂ :=
    Sum.elim (fun i => scorePlus Q (m i) (u i) (v i)) (fun i => scoreMinus Q (m i) (u i) (v i))
  have hF (t : ℝ) (k : Space3) : transform (scoreProfile Q m u v t) k =
      ∑ i, cis ((M i : ℝ) * t) * F i k := by
    rw [transform_scoreProfile, Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [M, F, Sum.elim_inl, Sum.elim_inr, Int.cast_neg]
  rw [harmonic_of_finite_transform l M F _ hF k, Fintype.sum_sum_type]
  congr 1

/-- The modulated derivative differentiates the unshifted Schwartz
quadratures on the spatial carrier trace. -/
theorem modulationD_scoreProfile {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (i : Axis) :
    modulationD Q (scoreProfile Q m u v) i =
      scoreProfile Q m (fun s => ∂_{axis i} (u s)) (fun s => ∂_{axis i} (v s)) := by
  funext t p
  let θ := t - Q * p 2
  let U : Test := ∑ s, (Real.cos (m s * θ) • u s + Real.sin (m s * θ) • v s)
  have hU : alongCarrier Q θ (scoreProfile Q m u v) = (U : Function3) := by
    funext x
    rw [scoreProfile_alongCarrier]
    simp only [U, sum_apply, add_apply, smul_apply, smul_eq_mul]
  have hD := congrFun (Canonical.Rapid.spatial (scoreProfile_regular Q m u v).1 Q θ i) p
  rw [hU] at hD
  change partialD (U : Function3) i p = modulationD Q (scoreProfile Q m u v) i (θ + Q * p 2) p at hD
  rw [show θ + Q * p 2 = t by dsimp only [θ]; ring] at hD
  rw [← hD, scoreProfile_apply]
  change (∂_{axis i} U) p = _
  simp only [U, lineDerivOp_sum, lineDerivOp_add, lineDerivOp_smul,
    sum_apply, add_apply, smul_apply, smul_eq_mul, θ]

private theorem scorePlus_deriv (Q : ℝ) (m : ℤ) (u v : Test) (i : Axis) (k : Space3) :
    scorePlus Q m (∂_{axis i} u) (∂_{axis i} v) k =
      Complex.I * ((k + (Q * (m : ℝ)) • axis 2) i : ℂ) * scorePlus Q m u v k := by
  simp only [scorePlus, ← Boson.Labels.transformSchwartz_apply,
    Boson.Labels.transformSchwartz_lineDeriv]
  ring

private theorem scoreMinus_deriv (Q : ℝ) (m : ℤ) (u v : Test) (i : Axis) (k : Space3) :
    scoreMinus Q m (∂_{axis i} u) (∂_{axis i} v) k =
      Complex.I * ((k - (Q * (m : ℝ)) • axis 2) i : ℂ) * scoreMinus Q m u v k := by
  simp only [scoreMinus, ← Boson.Labels.transformSchwartz_apply,
    Boson.Labels.transformSchwartz_lineDeriv]
  ring

/-- Each Fourier coefficient of the modulated derivative uses the same
shifted physical wavevector as the carrier's divided momentum bound. -/
theorem harmonic_modulationD_scoreProfile {ι : Type*} [Fintype ι] (Q : ℝ) (m : ι → ℤ)
    (u v : ι → Test) (i : Axis) (l : ℤ) (k : Space3) :
    harmonic (modulationD Q (scoreProfile Q m u v) i) l k =
      Complex.I * ((k + (Q * (l : ℝ)) • axis 2) i : ℂ) *
        harmonic (scoreProfile Q m u v) l k := by
  rw [modulationD_scoreProfile, harmonic_scoreProfile, harmonic_scoreProfile, mul_add]
  simp only [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : m a = l <;> simp [h, scorePlus_deriv]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : -m a = l
    · have hm : (l : ℝ) = -(m a : ℝ) := by exact_mod_cast h.symm
      simp only [h, ite_true, scoreMinus_deriv, hm, mul_neg, neg_smul, sub_eq_add_neg]
    · simp [h]

end QG.Scalar.Laboratory
