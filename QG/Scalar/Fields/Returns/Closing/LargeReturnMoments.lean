import QG.Scalar.Fields.Returns.Laws.Many

/-! Transfer centered mixed moments through ordinary Hilbert norm convergence
in the physical joint charge resolution. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral

private theorem real_integrable_of_graph {H : Hilbert} {X : Type} [MeasurableSpace X]
    (A : Spectral H X) {f : X → ℝ} (hf : Measurable f) {v z : H.E}
    (hg : Graph (A.mult fun p => (f p : ℂ)) v z) : Integrable f (A.law v) := by
  let := A.finite v
  have hm : Measurable (fun p => (f p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf
  have h2 := ((graphSpectral A hm).mp hg).1
  have h1 := h2.integrable (by norm_num)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp h1

/-- The difference of two real spectral expectations requires ordinary norm
closeness of the input vectors and bounds for the two multiplier outputs. -/
theorem real_spectral_integral_sub_bound {H : Hilbert} {X : Type} [MeasurableSpace X]
    (A : Spectral H X) {f : X → ℝ} (hf : Measurable f) {v u z y : H.E}
    (hv : Graph (A.mult fun p => (f p : ℂ)) v z)
    (hu : Graph (A.mult fun p => (f p : ℂ)) u y) :
    |(∫ p, f p ∂A.law v) - (∫ p, f p ∂A.law u)| ≤ ‖v - u‖ * (‖z‖ + ‖y‖) := by
  have hm : Measurable (fun p => (f p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hf
  have hd :
      ⟪v, z⟫_ℂ - ⟪u, y⟫_ℂ = ⟪v - u, z⟫_ℂ + ⟪y, v - u⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, symmetricPair (realSymmetric A hf) hu hv,
      symmetricPair (realSymmetric A hf) hu hu]
    abel
  have he := congrArg Complex.re hd
  simp only [graphDiag A hm hv, graphDiag A hm hu, integral_complex_ofReal,
    Complex.sub_re, Complex.ofReal_re] at he
  rw [he]
  calc
    _ ≤ ‖⟪v - u, z⟫_ℂ + ⟪y, v - u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪v - u, z⟫_ℂ‖ + ‖⟪y, v - u⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ * ‖z‖ + ‖y‖ * ‖v - u‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ := by ring

def chargeMonomial (a : Index → ℕ) (p : Four) : ℝ := ∏ i, at4 p i ^ a i

private theorem continuous_chargeMonomial (a : Index → ℕ) : Continuous (chargeMonomial a) := by
  apply continuous_finsetProd
  intro i _
  have hi : Continuous (fun p : Four => at4 p i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp continuous_snd
  exact hi.pow (a i)

private theorem chargeMonomial_double (a : Index → ℕ) (p : Four) :
    chargeMonomial (fun i => 2 * a i) p = chargeMonomial a p ^ 2 := by
  simp only [chargeMonomial, Nat.mul_comm 2, pow_mul, Finset.prod_pow]

/-- Transfer the mixed moments through a common normalization of the same
physical charge measure. The doubled moments supply the reference graph bounds. -/
theorem charge_momentConvergence_of_norm_compare {H : Hilbert} (A : Spectral H Four)
    {ψ φ : ℕ → H.E} {T : ℕ → Four → Four} {ν : Measure Four}
    (hT : ∀ n, Measurable (T n))
    (hclose : Tendsto (fun n => ‖ψ n - φ n‖) atTop (𝓝 0))
    (hgraph : ∀ a : Index → ℕ, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∃ y, Graph (A.mult fun p => (chargeMonomial a (T n p) : ℂ)) (ψ n) y ∧ ‖y‖ ≤ B)
    (href : ChargeMomentConvergence (fun n => (A.law (φ n)).map (T n)) ν) :
    ChargeMomentConvergence (fun n => (A.law (ψ n)).map (T n)) ν := by
  intro a
  let f := chargeMonomial a
  let g := chargeMonomial (fun i => 2 * a i)
  have hf : Continuous f := continuous_chargeMonomial a
  have hg : Continuous g := continuous_chargeMonomial _
  have hm (n : ℕ) : Measurable (fun p => (f (T n p) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp hf.measurable).comp (hT n)
  have hs (n : ℕ) : (fun p => ‖(f (T n p) : ℂ)‖ ^ 2) = g ∘ T n := by
    funext p
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (chargeMonomial_double a _).symm
  let M := ∫ p, g p ∂ν
  have h2 : Tendsto (fun n => ∫ p, g p ∂(A.law (φ n)).map (T n)) atTop (𝓝 M) :=
    (href (fun i => 2 * a i)).2.2
  have hRefGraph : ∀ᶠ n in atTop, ∃ y,
      Graph (A.mult fun p => (f (T n p) : ℂ)) (φ n) y ∧ ‖y‖ ≤ Real.sqrt (M + 1) := by
    filter_upwards [(href (fun i => 2 * a i)).2.1,
      h2.eventually_lt_const (lt_add_one M)] with n hi hn
    have hcomp : Integrable (g ∘ T n) (A.law (φ n)) :=
      hi.comp_aemeasurable (hT n).aemeasurable
    obtain ⟨y, hy⟩ := graphExists.mp ((A.domain _ (hm n) _).mpr (hs n ▸ hcomp))
    refine ⟨y, hy, Real.le_sqrt_of_sq_le ?_⟩
    rw [graphNorm A (hm n) hy, hs n]
    change (∫ p, g (T n p) ∂A.law (φ n)) ≤ M + 1
    rw [← integral_map (hT n).aemeasurable hg.aestronglyMeasurable]
    exact hn.le
  obtain ⟨B, hB⟩ := hgraph a
  refine ⟨(href a).1, hB.mono (fun n ⟨y, hy, _⟩ => ?_), ?_⟩
  · exact (integrable_map_measure hf.aestronglyMeasurable (hT n).aemeasurable).mpr
      (real_integrable_of_graph A (hf.measurable.comp (hT n)) hy)
  let I (v : ℕ → H.E) (n : ℕ) := ∫ p, f p ∂(A.law (v n)).map (T n)
  have hd : Tendsto (fun n => ‖I ψ n - I φ n‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (by simpa only [zero_mul] using hclose.mul_const (B + Real.sqrt (M + 1)))
    filter_upwards [hB, hRefGraph] with n ⟨z, hz, hzB⟩ ⟨y, hy, hyB⟩
    simp only [I, integral_map (hT n).aemeasurable hf.aestronglyMeasurable, Real.norm_eq_abs]
    exact (real_spectral_integral_sub_bound A (hf.measurable.comp (hT n)) hz hy).trans
      (mul_le_mul_of_nonneg_left (add_le_add hzB hyB) (norm_nonneg _))
  have href1 : Tendsto (I φ) atTop (𝓝 (∫ p, f p ∂ν)) := (href a).2.2
  have hdiff : Tendsto (fun n => I ψ n - I φ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hd
  change Tendsto (I ψ) atTop (𝓝 (∫ p, f p ∂ν))
  simpa only [sub_add_cancel, zero_add] using hdiff.add href1

private theorem norm_at4_le (p : Four) (i : Index) : ‖at4 p i‖ ≤ ‖p‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact norm_fst_le p
  · exact (PiLp.norm_apply_le p.2 j).trans (norm_snd_le p)

/-- The radial weight of the total degree dominates each mixed monomial. -/
theorem charge_monomial_graph_of_radial {H : Hilbert} (A : Spectral H Four)
    {T : Four → Four} (hT : Measurable T) (a : Index → ℕ) {v w : H.E}
    (h : Graph (A.mult fun p => (((1 + ‖T p‖) ^ (∑ i, a i) : ℝ) : ℂ)) v w) :
    ∃ y, Graph (A.mult fun p => (chargeMonomial a (T p) : ℂ)) v y ∧ ‖y‖ ≤ ‖w‖ := by
  have hmon : Measurable (fun p => (chargeMonomial a (T p) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_chargeMonomial a).measurable).comp hT
  have hrad : Measurable (fun p => (((1 + ‖T p‖) ^ (∑ i, a i) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.add hT.norm).pow_const _)
  have hbound (p : Four) : ‖(chargeMonomial a (T p) : ℂ)‖ ≤
      ‖(((1 + ‖T p‖) ^ (∑ i, a i) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1 + ‖T p‖) ^ (∑ i, a i) by positivity),
      chargeMonomial, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_at4_le (T p) i).trans (by linarith)) _
  simpa only [one_mul] using
    graphOfDomination hmon hrad h zero_le_one (ae_of_all _ fun p => by simpa using hbound p)

/-- The centered radial bounds and comparison-law moments discharge the
moment premise for the exact vacuum exit. LargeCharge remains a premise
on the original fixed incident sector. -/
theorem many_of_norm_compare {c : Constants} {x : Realized c} (w : Field x) (d : History)
    {r : Amp} {L b : ℕ → ℝ} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (hL : Tendsto L atTop atTop)
    (hc : ∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v)
    (C : ℕ → Four) (φ : ℕ → x.H.E)
    (hclose : Tendsto (fun n => ‖exitRun w d (L n) (b n) x.o - φ n‖) atTop (𝓝 0))
    (hrad : ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∃ y,
      Graph (x.C.charge.mult fun p => (((1 + ‖(b n ^ 2)⁻¹ • (p - C n)‖) ^ k : ℝ) : ℂ))
        (exitRun w d (L n) (b n) x.o) y ∧ ‖y‖ ≤ B)
    (href : ∀ ν : Measure Four, IsProbabilityMeasure ν →
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) →
      ChargeMomentConvergence (fun n => (x.C.charge.law (φ n)).map
        (fun p => (b n ^ 2)⁻¹ • (p - C n))) ν) :
    Many w d r L b := by
  apply many_of_moments w d hr he hL hc C
  intro ν hν hg
  let T (n : ℕ) (p : Four) : Four := (b n ^ 2)⁻¹ • (p - C n)
  have hT (n : ℕ) : Measurable (T n) := by unfold T; fun_prop
  exact charge_momentConvergence_of_norm_compare x.C.charge hT hclose
    (fun a => by
      obtain ⟨B, hB⟩ := hrad (∑ i, a i)
      refine ⟨B, hB.mono fun n ⟨u, hu, huB⟩ => ?_⟩
      obtain ⟨y, hy, hyu⟩ := charge_monomial_graph_of_radial x.C.charge (hT n) a hu
      exact ⟨y, hy, hyu.trans huB⟩)
    (href ν hν hg)

end QG.Scalar.Fields
