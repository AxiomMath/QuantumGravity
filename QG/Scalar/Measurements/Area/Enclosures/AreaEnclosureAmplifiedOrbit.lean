import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw

/-! Continuous spectral multipliers on amplified exponential orbits. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral Polynomial
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private polynomial_graph bounded_exp_integrable norm_square_exp_sum
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterOrbit
open private cut_exponential_graph from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter
open private enclosureExpSymbol_mul enclosureExpSymbol_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOneBody
open private screenExp_continuous from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private amplifiedWeight_log from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw

variable {H : Hilbert} {hbar : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

set_option maxHeartbeats 1200000 in
/-- Continuous functional calculus on a compact exponential orbit, when
its symbol has the displayed exponential value on the scalar model. -/
private theorem continuous_of_bounded_exp_orbit (D : Spectrum H) (hD : D.nonnegative)
    (l : Ω → ℝ) (hl : Measurable l) {B : ℝ} (hB : ∀ᵐ x ∂μ, |l x| ≤ B)
    (u : ℝ → H.E) {d : ℝ} (hd : 0 < d)
    (hStep : ∀ t : ℝ, Graph D.operator (u t) (u (t+1)))
    (hGram : ∀ s t : ℝ,
      ⟪u s,u t⟫_ℂ = ((∫ x, Real.exp ((s+t)*l x) ∂μ) : ℂ) / (d : ℂ))
    (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ)
    (he : ∀ x, f (Real.exp (l x)) = Real.exp (t * l x)) :
    Graph (D.mult fun x => (f x : ℂ)) (u 0) (u t) := by
  classical
  let A (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hA : Tendsto A atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun j : ℕ =>
    exists_polynomial_near_of_continuousOn 0 (j : ℝ) f
      hf.continuousOn
      (A j) (by dsimp [A]; positivity)
  let U (j : ℕ) := ∑ i ∈ Finset.range ((p j).natDegree+1), ((p j).coeff i : ℂ) • u i
  have hQ (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun j => (p j).eval x) atTop (𝓝 (f x)) := by
    obtain ⟨N,hN⟩ := exists_nat_ge x
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hA
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (by simpa only [Real.dist_eq] using (hp j x ⟨hx,hN.trans (Nat.cast_le.mpr hj)⟩).le)
  have hNorm (j : ℕ) : ‖U j - u t‖ ^ 2 =
      (∫ x, ((p j).eval (Real.exp (l x)) - f (Real.exp (l x))) ^ 2 ∂μ) / d := by
    let s := Finset.range ((p j).natDegree+1)
    let I : Finset (Option ℕ) := insert none (s.map Function.Embedding.some)
    let τ : Option ℕ → ℝ := fun i => i.elim t (fun k : ℕ => (k : ℝ))
    let c : Option ℕ → ℝ := fun i => i.elim (-1) ((p j).coeff)
    have hn := norm_square_exp_sum l hl hB u hGram I τ c
    have hI : (none : Option ℕ) ∉ s.map Function.Embedding.some := by simp
    have hs (x : Ω) : ∑ i ∈ I, c i * Real.exp (τ i * l x) =
        (p j).eval (Real.exp (l x)) - f (Real.exp (l x)) := by
      rw [show I = insert none (s.map Function.Embedding.some) from rfl, Finset.sum_insert hI,
        Finset.sum_map, eval_eq_sum_range, he]
      simp only [c,τ,Option.elim, Function.Embedding.some_apply, neg_one_mul, Real.exp_nat_mul]
      ring
    have hVec : ∑ i ∈ I, (c i : ℂ) • u (τ i) = U j - u t := by
      simp only [I, Finset.sum_insert hI, Finset.sum_map, c, τ, Option.elim,
        Function.Embedding.some_apply, Complex.ofReal_neg, Complex.ofReal_one,
        neg_smul, one_smul, U, s]
      abel
    simpa only [hVec, hs] using hn
  have hlim : Tendsto U atTop (𝓝 (u t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp B)
    have hh : ∀ᶠ j in atTop, dist (U j) (u t) ≤ A j * Real.sqrt (μ.real univ / d) := by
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
        have hCont : Continuous f := hf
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
  apply spectralGraph_of_pointwise_and_strong D (Complex.continuous_ofReal.measurable.comp hf.measurable)
    (fun j => Complex.continuous_ofReal.measurable.comp (p j).continuous.measurable)
    _ (fun j => polynomial_graph D u hStep (p j)) hlim
  filter_upwards [positiveAE hD (u 0)] with x hx
  exact (Complex.continuous_ofReal.tendsto _).comp (hQ x hx)

/-- The one-particle log of the literal amplified weight. -/
noncomputable def amplifiedLogSpectrum (KR : Spectrum areaEnclosureScreenHilbert) :
    Spectrum areaEnclosureScreenHilbert :=
  (marginal KR (Real.measurable_log.comp amplifiedWeight_measurable)).spectral

theorem amplifiedLogSpectrum_weight (KR : Spectrum areaEnclosureScreenHilbert) :
    (amplifiedLogSpectrum KR).mult (enclosureExpSymbol 1) =
      KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight) := by
  apply graphExt
  intro a b
  rw [amplifiedLogSpectrum, marginalGraph KR _ (enclosureExpSymbol_measurable _)]
  rw [← amplifiedWeight_eq]
  have he : enclosureExpSymbol 1 ∘ Real.log ∘ amplifiedWeight = fun k => (amplifiedWeight k : ℂ) := by
    funext k
    simp [Function.comp_apply, enclosureExpSymbol,
      Real.exp_log (zero_lt_one.trans_le (amplifiedWeight_ge_one k))]
  rw [he]

set_option maxHeartbeats 1500000 in
/-- On a bounded one-particle logarithmic band the exact amplified Fock
spectrum and the occupation of its one-particle orbit agree at every
nonnegative real spectral power. -/
theorem amplifiedOccupation_boundedOrbit (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) (a : dialScreen)
    (ha : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, k ∈ band freq m) :
    ∃ g : ℝ → dialScreen, g 0 = a ∧
      (∀ t, Graph ((amplifiedLogSpectrum KR).mult (enclosureExpSymbol t)) a (g t)) ∧
      (∀ t : ℝ, 0 ≤ t → Graph (W.mult (fun x => ((x ^ t : ℝ) : ℂ)))
        (screenExpOccupation F n a) (screenExpOccupation F n (g t))) := by
  let L := amplifiedLogSpectrum KR
  obtain ⟨g, hg⟩ : ∃ g : ℝ → dialScreen, ∀ t, Graph (L.mult (enclosureExpSymbol t)) a (g t) :=
    Classical.axiomOfChoice (cut_exponential_graph L ha)
  have hZero : g 0 = a := graphUnique (hg 0)
    (by rw [enclosureExpSymbol_zero]; exact graphOne L a)
  let u (t : ℝ) := screenExpOccupation F n (g t)
  have hStep (t : ℝ) : Graph W.operator (u t) (u (t+1)) := by
    apply graphMem.mpr
    apply hGraph
    rw [← amplifiedLogSpectrum_weight KR]
    apply coherentWeightGraph_occupation F _ _ n
    apply (graphProduct (enclosureExpSymbol_measurable t) (enclosureExpSymbol_measurable 1)
      (hg t)).mpr
    rw [enclosureExpSymbol_mul, add_comm 1 t]
    exact hg _
  let := L.finite a
  let μ := Measure.pi (fun _ : Fin n => L.law a)
  let l (k : Fin n → ℝ) := ∑ j, k j
  have hCoord : ∀ᵐ k ∂μ, ∀ j : Fin n, |k j| ≤ (m : ℝ) :=
    eventually_all.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => L.law a) (i := j)).eventually
        (ha.mono fun k hk => by simpa only
          [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using hk)
  have hB : ∀ᵐ k ∂μ, |l k| ≤ (n : ℝ) * m := by
    filter_upwards [hCoord] with k hk
    calc
      |l k| ≤ ∑ j, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (m : ℝ) := Finset.sum_le_sum fun j _ => hk j
      _ = _ := by simp
  refine ⟨g,hZero,hg,fun t ht => ?_⟩
  have horbit := continuous_of_bounded_exp_orbit (μ := μ) W hW l (by dsimp [l]; fun_prop) hB u
    (d := (n.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos n) hStep
    (by simpa only [u,l,μ,integral_complex_ofReal,Complex.ofReal_natCast] using
      occupationExpOrbit_gram F L n a g hg)
    (fun x => x ^ t) (Real.continuous_rpow_const ht) t
    (fun x => by rw [← Real.exp_mul, mul_comm (l x) t])
  simpa only [u, hZero] using horbit

end QG.Scalar.Laboratory.Enlargement
