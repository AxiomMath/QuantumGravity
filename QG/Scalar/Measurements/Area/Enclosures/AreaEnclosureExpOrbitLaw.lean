import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterOrbit
import QG.Oscillator.Moments

/-! The full scalar spectral measure of a bounded exponential orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private bounded_exp_integrable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterOrbit
open private measure_eq_of_moments from QG.Oscillator.Moments

variable {H : Hilbert} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Integer iterates and the bounded exponential Gram determine the full
spectral measure of the initial vector, with its original normalization. -/
theorem expOrbit_spectralLaw (D : Spectrum H) (hD : D.nonnegative)
    (l : Ω → ℝ) (hl : Measurable l) {B : ℝ} (hB : ∀ᵐ x ∂μ, |l x| ≤ B)
    (u : ℝ → H.E) {d : ℝ} (hd : 0 < d)
    (hStep : ∀ t : ℝ, Graph D.operator (u t) (u (t+1)))
    (hGram : ∀ s t : ℝ,
      ⟪u s,u t⟫_ℂ = ((∫ x, Real.exp ((s+t)*l x) ∂μ) : ℂ) / (d : ℂ)) :
    D.law (u 0) = ENNReal.ofReal d⁻¹ • Measure.map (fun x => Real.exp (l x)) μ := by
  let ν := D.law (u 0)
  let E (x : Ω) := Real.exp (l x)
  have hE : Measurable E := Real.measurable_exp.comp hl
  let ρ := ENNReal.ofReal d⁻¹ • Measure.map E μ
  let C := Real.exp B
  have hC : 0 < C := Real.exp_pos B
  let := D.finite (u 0)
  change ν = ρ
  have hPower (n : ℕ) : Graph (D.mult (freq ^ n)) (u 0) (u n) := by
    have hIter : ∀ n : ℕ, ∀ t : ℝ, iteratedGraph D.operator n (u t) (u (t+n)) := by
      intro n
      induction n with
      | zero => intro t; simp [iteratedGraph]
      | succ n ih =>
        intro t
        refine ⟨u (t+1),hStep t,?_⟩
        rw [show t + (↑(n+1) : ℝ) = t+1 + n by push_cast; ring]
        exact ih (t+1)
    simpa only [zero_add] using (iteratedGraph_iff D freqMeas n _ _).mp (hIter n 0)
  have hMoment (n : ℕ) :
      (∫ k, k^n ∂ν) = (∫ x, (Real.exp (l x))^n ∂μ) / d := by
    have h1 := graphDiag D (freqMeas.pow_const n) (hPower n)
    have h2 := hGram 0 n
    simp only [zero_add, Real.exp_nat_mul] at h2
    rw [h2] at h1
    have he := congrArg Complex.re h1.symm
    simpa only [freq, Pi.pow_apply, ← Complex.ofReal_pow, integral_complex_ofReal,
      ← Complex.ofReal_div, Complex.ofReal_re] using he
  have hpos : ∀ᵐ k ∂ν, 0 ≤ k := positiveAE hD _
  have hBound (n : ℕ) : (∫ k, k^n ∂ν) ≤ C^n * (μ.real univ / d) := by
    rw [hMoment]
    have he : Integrable (fun x => Real.exp (l x)^n) μ := by
      simpa only [Real.exp_nat_mul] using bounded_exp_integrable l hl hB n
    have hle : ∀ᵐ x ∂μ, Real.exp (l x)^n ≤ C^n := by
      filter_upwards [hB] with x hx
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)) n
    calc
      _ ≤ (∫ _ : Ω, C^n ∂μ) / d :=
        (div_le_div_iff_of_pos_right hd).mpr (integral_mono_ae he (integrable_const _) hle)
      _ = C^n * (μ.real univ / d) := by rw [integral_const, smul_eq_mul]; ring
  have hInt (n : ℕ) : Integrable (fun k : ℝ => k^n) ν := by
    have h := MemLp.integrable one_le_two ((graphSpectral D (freqMeas.pow_const n)).mp (hPower n)).1
    simpa only [freq, Pi.pow_apply, ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
      Complex.ofReal_re] using h.re
  have hTail {r : ℝ} (hr : C < r) : ν (Ioi r) = 0 := by
    have hr₀ : 0 < r := hC.trans hr
    have hLE (n : ℕ) : ν.real (Ioi r) ≤ (C/r)^n * (μ.real univ / d) := by
      have hm : ∀ᵐ k ∂ν, (Ioi r).indicator (fun _ => r^n) k ≤ k^n := by
        filter_upwards [hpos] with k hk
        by_cases h : k ∈ Ioi r
        · rw [indicator_of_mem h]
          exact pow_le_pow_left₀ hr₀.le h.le n
        · rw [indicator_of_notMem h]
          exact pow_nonneg hk _
      have hint := integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) (hInt n) hm
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul] at hint
      rw [div_pow, div_mul_eq_mul_div]
      apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
      exact hint.trans (hBound n)
    have hlim : Tendsto (fun n : ℕ => (C/r)^n * (μ.real univ / d)) atTop (𝓝 0) := by
      have hq : ‖C/r‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity), div_lt_one hr₀]
        exact hr
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const _
    have h0 : ν.real (Ioi r) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hLE)
    have hz : ν.real (Ioi r) = 0 := le_antisymm h0 measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
    exact hz.resolve_right (measure_ne_top ν _)
  have hSupp : ∀ᵐ k ∂ν, |k| ≤ C := by
    have hUnion : Ioi C = ⋃ n : ℕ, Ioi (C+1/((n : ℝ)+1)) := by
      ext k
      constructor
      · intro hk
        have hp : 0 < k-C := sub_pos.mpr hk
        have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp
        obtain ⟨n,hn⟩ := ht.exists
        exact mem_iUnion.mpr ⟨n,by show C+1/((n : ℝ)+1)<k; linarith⟩
      · intro hk
        obtain ⟨n,hn⟩ := mem_iUnion.mp hk
        exact (lt_add_of_pos_right C (by positivity : 0 < 1/((n : ℝ)+1))).trans hn
    have hle : ∀ᵐ k ∂ν, k ≤ C := by
      rw [ae_iff]
      simp only [not_le]
      change ν (Ioi C) = 0
      rw [hUnion, measure_iUnion_null_iff]
      intro n
      exact hTail (lt_add_of_pos_right C (by positivity))
    filter_upwards [hpos,hle] with k hk hkc
    simpa only [abs_of_nonneg hk] using hkc
  have hExp : Integrable (fun k : ℝ => Real.exp (1 * |k|)) ν := by
    refine (integrable_const (Real.exp C)).mono' (by fun_prop) ?_
    filter_upwards [hSupp] with k hk
    simpa only [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp] using hk
  have hρ : Integrable (fun k : ℝ => Real.exp (1 * |k|)) ρ := by
    have he : Integrable (fun k : ℝ => Real.exp (1 * |k|)) (Measure.map E μ) := by
      rw [integrable_map_measure (show Measurable (fun k : ℝ => Real.exp (1 * |k|)) by fun_prop).aestronglyMeasurable hE.aemeasurable]
      refine (integrable_const (Real.exp C)).mono' (by fun_prop) ?_
      filter_upwards [hB] with k hk
      simp only [E, Function.comp_apply, one_mul, abs_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans hk)
    exact he.smul_measure ENNReal.ofReal_ne_top
  apply measure_eq_of_moments zero_lt_one hExp hρ
  intro n
  rw [hMoment, show ρ = ENNReal.ofReal d⁻¹ • Measure.map E μ from rfl,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le), smul_eq_mul,
    integral_map hE.aemeasurable (show Measurable (fun k : ℝ => k^n) by fun_prop).aestronglyMeasurable]
  ring

end QG.Scalar.Laboratory.Enlargement
