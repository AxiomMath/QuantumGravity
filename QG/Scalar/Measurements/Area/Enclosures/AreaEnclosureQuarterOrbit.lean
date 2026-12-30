import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterReduction
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The quarter power on a bounded exponential orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral Polynomial
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert} {hbar : ℝ}

private theorem polynomial_graph (D : Spectrum H) (u : ℝ → H.E)
    (hStep : ∀ t : ℝ, Graph D.operator (u t) (u (t+1))) (p : ℝ[X]) :
    Graph (D.mult (fun x => ((p.eval x : ℝ) : ℂ))) (u 0)
      (∑ j ∈ Finset.range (p.natDegree+1), (p.coeff j : ℂ) • u j) := by
  have hi : ∀ (j : ℕ) (t : ℝ), iteratedGraph D.operator j (u t) (u (t+j)) := by
    intro j
    induction j with
    | zero => intro t; simp [iteratedGraph]
    | succ j ih =>
      intro t
      refine ⟨u (t+1),hStep t,?_⟩
      rw [show t + (↑(j+1) : ℝ) = t+1 + j by push_cast; ring]
      exact ih (t+1)
  have hmono (j : ℕ) :
      Graph (D.mult (fun x => ((p.coeff j * x^j : ℝ) : ℂ))) (u 0)
        ((p.coeff j : ℂ) • u j) := by
    have h := (iteratedGraph_iff D freqMeas j _ _).mp (hi j 0)
    have he : (p.coeff j : ℂ) • (fun x => freq x ^ j) = (fun x => ((p.coeff j * x^j : ℝ) : ℂ)) := by
      funext x
      simp [freq, smul_eq_mul]
    have h' := graphSmul (freqMeas.pow_const j) h (p.coeff j)
    rw [he, zero_add] at h'
    exact h'
  have hsum (s : Finset ℕ) :
      Graph (D.mult (fun x => ((∑ j ∈ s, p.coeff j * x^j : ℝ) : ℂ))) (u 0)
        (∑ j ∈ s, (p.coeff j : ℂ) • u j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Complex.ofReal_zero, zero_smul] using graphConst D (u 0) 0
    | insert j s hjs ih =>
      simpa only [Finset.sum_insert hjs, Complex.ofReal_add, ← Pi.add_def] using
        graphAdd (show Measurable (fun x : ℝ => ((p.coeff j * x^j : ℝ) : ℂ)) by fun_prop)
          (show Measurable (fun x : ℝ => ((∑ j ∈ s, p.coeff j * x^j : ℝ) : ℂ)) by fun_prop)
          (hmono j) ih
  simpa only [← eval_eq_sum_range] using hsum (Finset.range (p.natDegree+1))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem bounded_exp_integrable (l : Ω → ℝ) (hl : Measurable l) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |l x| ≤ B) (t : ℝ) :
    Integrable (fun x => Real.exp (t * l x)) μ := by
  refine (integrable_const (Real.exp (|t| * B))).mono' (by fun_prop) ?_
  filter_upwards [hB] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  calc
    t * l x ≤ |t * l x| := le_abs_self _
    _ = |t| * |l x| := abs_mul _ _
    _ ≤ |t| * B := mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem norm_square_exp_sum (l : Ω → ℝ) (hl : Measurable l) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, |l x| ≤ B) (u : ℝ → H.E) {d : ℝ}
    (hGram : ∀ s t : ℝ,
      ⟪u s,u t⟫_ℂ = ((∫ x, Real.exp ((s+t)*l x) ∂μ) : ℂ) / (d : ℂ))
    {ι : Type*} (I : Finset ι) (t c : ι → ℝ) :
    ‖∑ i ∈ I, (c i : ℂ) • u (t i)‖ ^ 2 =
      (∫ x, (∑ i ∈ I, c i * Real.exp (t i * l x)) ^ 2 ∂μ) / d := by
  have hi (i j : ι) : Integrable (fun x =>
      (c i * Real.exp (t i*l x)) * (c j * Real.exp (t j*l x))) μ := by
    convert (bounded_exp_integrable l hl hB (t i+t j)).const_mul (c i * c j) using 1
    ext x
    rw [add_mul, Real.exp_add]
    ring
  have he (i j : ι) : (∫ x, (c i * Real.exp (t i*l x)) * (c j * Real.exp (t j*l x)) ∂μ) =
      c i * c j * ∫ x, Real.exp ((t i+t j)*l x) ∂μ := by
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [add_mul, Real.exp_add]
    ring
  have hs : (∫ x, (∑ i ∈ I, c i * Real.exp (t i*l x)) ^ 2 ∂μ) =
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * ∫ x, Real.exp ((t i+t j)*l x) ∂μ := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum I (fun i _ => integrable_finsetSum I (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum I (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => he i j
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, hGram, Complex.conj_ofReal]
  simp only [RCLike.re_eq_complex_re, integral_complex_ofReal]
  rw [hs, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

set_option maxHeartbeats 1200000 in
/-- A compact scalar exponential model of an orbit determines the quarter
power of the actual spectral operator on its initial vector. -/
theorem quarter_of_bounded_exp_orbit (D : Spectrum H) (hD : D.nonnegative)
    (l : Ω → ℝ) (hl : Measurable l) {B : ℝ} (hB : ∀ᵐ x ∂μ, |l x| ≤ B)
    (u : ℝ → H.E) {d : ℝ} (hd : 0 < d)
    (hStep : ∀ t : ℝ, Graph D.operator (u t) (u (t+1)))
    (hGram : ∀ s t : ℝ,
      ⟪u s,u t⟫_ℂ = ((∫ x, Real.exp ((s+t)*l x) ∂μ) : ℂ) / (d : ℂ)) :
    Graph (D.mult commutantQuarterSymbol) (u 0) (u (1/4)) := by
  classical
  let f (x : ℝ) := Real.sqrt (Real.sqrt x)
  let A (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hA : Tendsto A atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun j : ℕ =>
    exists_polynomial_near_of_continuousOn 0 (j : ℝ) f
      (show ContinuousOn f _ from (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousOn)
      (A j) (by dsimp [A]; positivity)
  let U (j : ℕ) := ∑ i ∈ Finset.range ((p j).natDegree+1), ((p j).coeff i : ℂ) • u i
  have hQ (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun j => (p j).eval x) atTop (𝓝 (f x)) := by
    obtain ⟨N,hN⟩ := exists_nat_ge x
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hA
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (by simpa only [Real.dist_eq] using (hp j x ⟨hx,hN.trans (Nat.cast_le.mpr hj)⟩).le)
  have he (x : Ω) : f (Real.exp (l x)) = Real.exp ((1/4 : ℝ) * l x) := by
    have hhalf (r : ℝ) : Real.sqrt (Real.exp r) = Real.exp (r / 2) := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_nonneg _)).mp
      rw [Real.sq_sqrt (Real.exp_nonneg _), pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [show f (Real.exp (l x)) = Real.sqrt (Real.sqrt (Real.exp (l x))) from rfl, hhalf, hhalf]
    congr 1
    ring
  have hNorm (j : ℕ) : ‖U j - u (1/4)‖ ^ 2 =
      (∫ x, ((p j).eval (Real.exp (l x)) - f (Real.exp (l x))) ^ 2 ∂μ) / d := by
    let s := Finset.range ((p j).natDegree+1)
    let I : Finset (Option ℕ) := insert none (s.map Function.Embedding.some)
    let t : Option ℕ → ℝ := fun i => i.elim (1/4) (fun k : ℕ => (k : ℝ))
    let c : Option ℕ → ℝ := fun i => i.elim (-1) ((p j).coeff)
    have hn := norm_square_exp_sum l hl hB u hGram I t c
    have hI : (none : Option ℕ) ∉ s.map Function.Embedding.some := by simp
    have hs (x : Ω) : ∑ i ∈ I, c i * Real.exp (t i * l x) =
        (p j).eval (Real.exp (l x)) - f (Real.exp (l x)) := by
      rw [show I = insert none (s.map Function.Embedding.some) from rfl, Finset.sum_insert hI,
        Finset.sum_map, eval_eq_sum_range, he]
      simp only [c,t,Option.elim, Function.Embedding.some_apply, neg_one_mul, Real.exp_nat_mul]
      ring
    have hVec : ∑ i ∈ I, (c i : ℂ) • u (t i) = U j - u (1/4) := by
      simp only [I, Finset.sum_insert hI, Finset.sum_map, c, t, Option.elim,
        Function.Embedding.some_apply, Complex.ofReal_neg, Complex.ofReal_one,
        neg_smul, one_smul, U, s]
      abel
    simpa only [hVec, hs] using hn
  have hlim : Tendsto U atTop (𝓝 (u (1/4))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp B)
    have hh : ∀ᶠ j in atTop, dist (U j) (u (1/4)) ≤ A j * Real.sqrt (μ.real univ / d) := by
      filter_upwards [eventually_ge_atTop N] with j hj
      have hb : ∀ᵐ x ∂μ, 0 ≤ ((p j).eval (Real.exp (l x)) - f (Real.exp (l x))) ^ 2 ∧
          ((p j).eval (Real.exp (l x)) - f (Real.exp (l x))) ^ 2 ≤ (A j)^2 := by
        filter_upwards [hB] with x hx
        refine ⟨sq_nonneg _, ?_⟩
        rw [← sq_abs ((p j).eval (Real.exp (l x)) - f (Real.exp (l x)))]
        apply pow_le_pow_left₀ (abs_nonneg _) (hp j _ ⟨(Real.exp_pos _).le, ?_⟩).le 2
        exact (((Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans hN)).trans (Nat.cast_le.mpr hj)
      let h := fun x => ((p j).eval (Real.exp (l x)) - f (Real.exp (l x))) ^ 2
      have hi : Integrable h μ := (integrable_const ((A j)^2)).mono' (by
        have hCont : Continuous f := Real.continuous_sqrt.comp Real.continuous_sqrt
        fun_prop) (hb.mono fun x hx => by simpa only [h, Real.norm_of_nonneg hx.1] using hx.2)
      rw [dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [A]; positivity)).mp
      rw [hNorm, mul_pow, Real.sq_sqrt (div_nonneg measureReal_nonneg hd.le)]
      apply (div_le_iff₀ hd).mpr
      have hInt := integral_mono_ae hi (integrable_const ((A j)^2)) (hb.mono fun _ hx => hx.2)
      rw [integral_const, smul_eq_mul] at hInt
      calc
        _ ≤ μ.real univ * A j ^ 2 := hInt
        _ = _ := by field_simp
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hh (by
      simpa only [zero_mul] using hA.mul_const (Real.sqrt (μ.real univ / d)))
  apply spectralGraph_of_pointwise_and_strong D commutantQuarterSymbol_measurable
    (fun j => Complex.continuous_ofReal.measurable.comp (p j).continuous.measurable)
    _ (fun j => polynomial_graph D u hStep (p j)) hlim
  filter_upwards [positiveAE hD (u 0)] with x hx
  exact (Complex.continuous_ofReal.tendsto _).comp (hQ x hx)

end QG.Scalar.Laboratory.Enlargement
