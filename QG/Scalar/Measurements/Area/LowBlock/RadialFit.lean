import QG.Scalar.Measurements.Area.LowBlock.RadialFitPolynomial
import QG.Scalar.Measurements.Area.LowBlock.MomentFit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact positive radial moment inversion by polynomials in the squared radius. -/

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open RadialFit

private theorem continuous_eval (P : ℝ[X]) : Continuous (fun x => P.eval x) :=
  continuous_iff_continuousAt.mpr fun _ => P.differentiableAt.continuousAt

private theorem integrable_of_radial_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private def momentRead (m : ℕ) (μ : Measure ℝ) (Q : ℝ[X]) :
    EuclideanSpace ℝ (Fin (m+1)) :=
  WithLp.toLp 2 (fun j => ∫ x, x^(j : ℕ)*Q.eval (x^2) ∂μ)

private theorem inner_momentRead {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2)
    (a : EuclideanSpace ℝ (Fin (m+1))) (Q : ℝ[X]) :
    ⟪a,momentRead m μ Q⟫_ℝ = ∫ x, (testPolynomial a).eval x*Q.eval (x^2) ∂μ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h (j : Fin (m+1)) :
      (∫ x, (a j*x^(j : ℕ))*Q.eval (x^2) ∂μ) =
        a j * (∫ x, x^(j : ℕ)*Q.eval (x^2) ∂μ) := by
    simp only [mul_assoc, integral_const_mul]
  simp only [dotProduct, Pi.star_apply, star_trivial, momentRead, WithLp.ofLp_toLp,
    testPolynomial_eval, sum_mul]
  have hInt (j : Fin (m+1)) : Integrable (fun x => a j*x^(j : ℕ)*Q.eval (x^2)) μ :=
    integrable_of_radial_support hSupport
      ((continuous_const.mul (continuous_id.pow (j : ℕ))).mul ((continuous_eval Q).comp (continuous_id.pow 2)))
  rw [integral_finsetSum univ (fun j _ => hInt j)]
  simp only [h]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem mass_lower_for_unit_test {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2)
    (hDom : ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) •
      volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤ μ)
    {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1) :
    Real.exp (-27*((m : ℝ)+1)^2) ≤ ∫ x, ((testPolynomial a).eval x)^2 ∂μ := by
  let P := testPolynomial a
  let R := (m : ℝ)+1
  let I := Icc (1/2 : ℝ) (3/2)
  obtain ⟨u,v,hu,hv,hlen,hQ⟩ := exists_test_interval ha
  let J := Icc u v
  have hJ : J ⊆ I := Icc_subset_Icc hu hv
  have hR : 1 ≤ R^2 := one_le_pow₀ (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hUv : u ≤ v := sub_nonneg.mp (by rw [hlen]; positivity)
  have hInt {s t : ℝ} : IntegrableOn (fun x => (P.eval x)^2) (Icc s t) volume :=
    ((continuous_eval P).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hIntμ := integrable_of_radial_support hSupport ((continuous_eval P).pow 2)
  have hxy : 0 ≤ᵐ[μ] fun x => (P.eval x)^2 := ae_of_all _ (fun _ => sq_nonneg _)
  have hJlow :
      volume.real J * Real.exp (-20*R^2) ≤ ∫ x in J, (P.eval x)^2 := by
    have hm := integral_mono_ae (integrable_const (Real.exp (-20*R^2))) hInt
      ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono hQ)
    simpa only [setIntegral_const, smul_eq_mul] using hm
  have hIntLow : ∫ x in J, (P.eval x)^2 ≤ ∫ x in I, (P.eval x)^2 :=
    integral_mono_measure (Measure.restrict_mono hJ le_rfl)
      (ae_of_all _ (fun _ => sq_nonneg _)) hInt
  have hDom' := integral_mono_measure hDom hxy hIntμ
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at hDom'
  have hl : Real.exp (-6*R^2) ≤ volume.real J := by
    change _ ≤ volume.real (Icc u v)
    rw [Real.volume_real_Icc_of_le hUv, hlen]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (2 : ℝ)^3 = 8 by norm_num]
        using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3
    have hden : 8*R^2 ≤ Real.exp (6*R^2) := calc
      _ ≤ Real.exp 3*Real.exp (R^2) := mul_le_mul h8
        (by linarith [Real.add_one_le_exp (R^2)]) (sq_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [show -6*R^2 = -(6*R^2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hden
  have hml : Real.exp (-R^2) ≤ Real.exp (-((m : ℝ)^2)) := by
    apply Real.exp_le_exp.mpr
    dsimp [R]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ = Real.exp (-R^2) * (Real.exp (-6*R^2)*Real.exp (-20*R^2)) := by
      simp only [← Real.exp_add, R]
      congr 1
      ring
    _ ≤ Real.exp (-((m : ℝ)^2)) * (volume.real J * Real.exp (-20*R^2)) :=
      mul_le_mul hml (mul_le_mul_of_nonneg_right hl (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
    _ ≤ Real.exp (-((m : ℝ)^2)) * (∫ x in I, (P.eval x)^2) :=
      mul_le_mul_of_nonneg_left (hJlow.trans hIntLow) (Real.exp_nonneg _)
    _ ≤ _ := hDom'

private theorem support_for_radial_fit {m : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hSupport : ∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2) (hMass : μ.real univ ≤ Real.exp ((m : ℝ)^2))
    (hDom : ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) •
      volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤ μ)
    {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ fitDegree m ∧
      (∀ j : ℕ, |Q.coeff j| ≤
        Real.exp (8*((fitDegree m : ℝ)+1)^2+4*((m : ℝ)+1)^2)) ∧
      Real.exp (-33*((m : ℝ)+1)^2) ≤ ⟪a,momentRead m μ Q⟫_ℝ := by
  let P := testPolynomial a
  let R := (m : ℝ)+1
  obtain ⟨Q,hdeg,happ,hcoef⟩ := exists_test_approximation ha
  refine ⟨Q,hdeg,hcoef,?_⟩
  rw [inner_momentRead hSupport]
  have hR : 1 ≤ R^2 := one_le_pow₀ (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hIntP : Integrable (fun x => (P.eval x)^2) μ :=
    integrable_of_radial_support hSupport ((continuous_eval P).pow 2)
  have hIntQ : Integrable (fun x => P.eval x * Q.eval (x^2)) μ :=
    integrable_of_radial_support hSupport
      ((continuous_eval P).mul ((continuous_eval Q).comp (continuous_id.pow 2)))
  have hDiff : |(∫ x, P.eval x * Q.eval (x^2) ∂μ)-(∫ x, (P.eval x)^2 ∂μ)| ≤
      Real.exp (-33*R^2) := by
    rw [← integral_sub hIntQ hIntP, ← Real.norm_eq_abs]
    calc
      _ ≤ (Real.exp (4*R^2)*Real.exp (-1000*R^2))*μ.real univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards [hSupport] with x hx
        rw [Real.norm_eq_abs, show P.eval x * Q.eval (x^2) - (P.eval x)^2 =
          P.eval x * (Q.eval (x^2)-P.eval x) by ring, abs_mul]
        exact mul_le_mul (testPolynomial_bound ha (by
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2])) (happ x hx) (abs_nonneg _) (Real.exp_nonneg _)
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hMass (by positivity)).trans ?_
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hL := mass_lower_for_unit_test hSupport hDom ha
  have hBudget : 2*Real.exp (-33*R^2) ≤ Real.exp (-27*R^2) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change Real.exp (-33*R^2) ≤ ∫ x, P.eval x * Q.eval (x^2) ∂μ
  change Real.exp (-27*R^2) ≤ ∫ x, (P.eval x)^2 ∂μ at hL
  linarith [(abs_le.mp hDiff).1]

private theorem fitDegree_le_pow {m : ℕ} (hm : 1024 ≤ m) : fitDegree m ≤ m^5 := by
  change m*(65536*(m+1)^2+1) ≤ m^5
  have h := Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 2
  have h2 : 524288 ≤ m^2 :=
    (by decide : 524288 ≤ 1024^2).trans (Nat.pow_le_pow_left hm 2)
  have h1 : 1 ≤ m^2 := Nat.one_le_pow _ _ (by omega)
  have h4 : 65536*(m+1)^2+1 ≤ m^4 := calc
    _ ≤ 65536*(2*m)^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 65536 h) 1
    _ ≤ 524288*m^2 := by nlinarith
    _ ≤ m^2*m^2 := Nat.mul_le_mul_right (m^2) h2
    _ = _ := by ring
  exact (Nat.mul_le_mul_left m h4).trans_eq (by ring)

private theorem coefficient_budget {m : ℕ} (hm : 1024 ≤ m) :
    8*((fitDegree m : ℝ)+1)^2+37*((m : ℝ)+1)^2+1 ≤ (m : ℝ)^12 := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ m := by linarith
  have hdeg : (fitDegree m : ℝ) ≤ (m : ℝ)^5 := by exact_mod_cast fitDegree_le_pow hm
  have hpow : (1 : ℝ) ≤ (m : ℝ)^5 := one_le_pow₀ h1
  have hD : ((fitDegree m : ℝ)+1)^2 ≤ (2*(m : ℝ)^5)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hM : ((m : ℝ)+1)^2 ≤ (2*(m : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hZ : (m : ℝ)^2 ≤ (m : ℝ)^10 := pow_le_pow_right₀ h1 (by decide)
  have h181 : (181 : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have h10 : (1 : ℝ) ≤ (m : ℝ)^10 := one_le_pow₀ h1
  calc
    _ ≤ 181*(m : ℝ)^10 := by nlinarith only [hD,hM,hZ,h10]
    _ ≤ (m : ℝ)^2*(m : ℝ)^10 := mul_le_mul_of_nonneg_right h181 (by positivity)
    _ = _ := by ring

/-- Exact inversion of the first radial moments by a polynomial in the squared
radius. The quantitative bounds are uniform in the measure and target vector. -/
theorem radialMomentPolynomial {m : ℕ} (hm : 1024 ≤ m) (μ : Measure ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2)
    (hmass : μ univ ≤ ENNReal.ofReal (Real.exp ((m : ℝ)^2)))
    (hd : ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) • volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤ μ)
    (y : EuclideanSpace ℝ (Fin (m+1))) : ∃ Q : ℝ[X], Q.natDegree ≤ m^5 ∧
      (∀ j : Fin (m+1), (∫ x, x^(j : ℕ)*Q.eval (x^2) ∂μ) = y j) ∧
      (∀ j : ℕ, |Q.coeff j| ≤ Real.exp ((m : ℝ)^12)*‖y‖) := by
  let _ : IsFiniteMeasure μ := (isFiniteMeasure_iff μ).2 (hmass.trans_lt ENNReal.ofReal_lt_top)
  have hMass : μ.real univ ≤ Real.exp ((m : ℝ)^2) := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmass
  let R := (m : ℝ)+1
  let B := Real.exp (8*((fitDegree m : ℝ)+1)^2+4*R^2)
  let A : Set ℝ[X] := {p | p.natDegree ≤ fitDegree m ∧ ∀ j : ℕ, |p.coeff j| ≤ B}
  let d := Real.exp (-33*R^2)
  have hlo : ∀ a : EuclideanSpace ℝ (Fin (m+1)), ‖a‖ = 1 →
      ∃ P ∈ A, d ≤ ⟪a,momentRead m μ P⟫_ℝ := by
    intro a ha
    obtain ⟨P,hP,hB,hlo⟩ := support_for_radial_fit hs hMass hd ha
    exact ⟨P,⟨hP,hB⟩,hlo⟩
  obtain ⟨n,_,p,w,hp,hfit,hprice⟩ := exists_moment_fit A (momentRead m μ) y
    (show 0 < d from Real.exp_pos _) hlo
  let Q : ℝ[X] := ∑ i : Fin n, w i • p i
  refine ⟨Q,?_,?_,?_⟩
  · have hdeg : Q.natDegree ≤ fitDegree m := natDegree_sum_le_of_forall_le univ
      (fun i => w i • p i) (fun i _ => (natDegree_smul_le _ _).trans (hp i).1)
    exact hdeg.trans (fitDegree_le_pow hm)
  · intro j
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin (m+1)) => z j) hfit
    have hsum :
        (∑ i : Fin n, w i • momentRead m μ (p i) : EuclideanSpace ℝ (Fin (m+1))) j =
        ∑ i : Fin n, w i*(∫ x, x^(j : ℕ)*(p i).eval (x^2) ∂μ) := by
      change (WithLp.linearEquiv 2 ℝ (Fin (m+1) → ℝ) (∑ i : Fin n, w i • momentRead m μ (p i))) j = _
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hsum] at hv
    simp only [Q, eval_finsetSum, eval_smul, smul_eq_mul, mul_sum]
    have hInt (i : Fin n) : Integrable (fun x => x^(j : ℕ)*(w i*(p i).eval (x^2))) μ :=
      integrable_of_radial_support hs ((continuous_id.pow (j : ℕ)).mul
        (continuous_const.mul ((continuous_eval (p i)).comp (continuous_id.pow 2))))
    rw [integral_finsetSum univ (fun i _ => hInt i)]
    have hterm (i : Fin n) :
        (∫ x, x^(j : ℕ)*(w i*(p i).eval (x^2)) ∂μ) =
          w i*(∫ x, x^(j : ℕ)*(p i).eval (x^2) ∂μ) := by
      simp only [mul_left_comm (_ ^ (j : ℕ)), integral_const_mul]
    simpa only [hterm] using hv
  · intro j
    have hB : 0 ≤ B := Real.exp_nonneg _
    simp only [Q, finsetSum_coeff, coeff_smul, smul_eq_mul]
    calc
      _ ≤ ∑ i : Fin n, |w i*(p i).coeff j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |w i| * B := sum_le_sum (fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hp i).2 j) (abs_nonneg _))
      _ = (∑ i : Fin n, |w i|)*B := (sum_mul _ _ _).symm
      _ ≤ (2*‖y‖/d)*B := mul_le_mul_of_nonneg_right hprice hB
      _ = 2*(B*Real.exp (33*R^2))*‖y‖ := by
        dsimp only [d]
        rw [show -33*R^2 = -(33*R^2) by ring, Real.exp_neg, div_inv_eq_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
        simp only [B, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [coefficient_budget hm, show R = (m : ℝ)+1 from rfl]

/-- The same degree and coefficient exponent can be used in the eventual moment
fit, with a threshold independent of the measure and target vector. -/
theorem exists_radialMomentPolynomial :
    ∃ C K : ℕ, ∀ m ≥ K, ∀ μ : Measure ℝ,
      (∀ᵐ x ∂μ, x ∈ Icc (1/4 : ℝ) 2) →
      μ univ ≤ ENNReal.ofReal (Real.exp ((m : ℝ)^2)) →
      ENNReal.ofReal (Real.exp (-((m : ℝ)^2))) • volume.restrict (Icc (1/2 : ℝ) (3/2)) ≤ μ →
      ∀ y : EuclideanSpace ℝ (Fin (m+1)), ∃ Q : ℝ[X], Q.natDegree ≤ m^C ∧
        (∀ j : Fin (m+1), (∫ x, x^(j : ℕ)*Q.eval (x^2) ∂μ) = y j) ∧
        (∀ j : ℕ, |Q.coeff j| ≤ Real.exp ((m : ℝ)^C)*‖y‖) := by
  refine ⟨12,1024,fun m hm μ hs hmass hd y => ?_⟩
  obtain ⟨Q,hQ,hfit,hcoeff⟩ := radialMomentPolynomial hm μ hs hmass hd y
  exact ⟨Q,hQ.trans (Nat.pow_le_pow_right (by omega) (by decide)),hfit,hcoeff⟩

end QG.Scalar.Measurements.Area.LowBlock
