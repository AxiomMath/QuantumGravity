import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpNarrowSum
import QG.Spectral.Core
import QG.ScalarModel.ScalarTests

/-! Assembly of the physical sharp prices from the fixed-row estimate and
explicit estimates for the complementary cutoff and the normalized forms. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Topology ENNReal
open QG.Canonical.BindingRanges

namespace QG.Scalar.Binding

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {f : Factors x} {M : Body.Assignment f p}

/-- The complementary summand of the actual sharp cutoff at a given slack. -/
def sharpComplementLimit (M : Body.Assignment f p) (ε : ℝ) : Prop :=
  Tendsto (fun u : ℝ =>
    ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
      (1 - M.fixed) * pullOp x.J (x.D.energy.P (Iic (c.mass*u)))‖) atTop (𝓝 0)

/-- Combine the fixed-row ceiling with the complementary cutoff in operator norm. -/
theorem sharpLimitOfComplement {ε : ℝ} (hε : 0 < ε)
    (C : Compression M)
    (complement : sharpComplementLimit M ε) :
    Tendsto (fun u : ℝ =>
      ‖x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u} *
        pullOp x.J (x.D.energy.P (Iic (c.mass*u)))‖) atTop (𝓝 0) := by
  let K (u : ℝ) := x.F.energy.P {d | p.κ^(8/5:ℝ) * (d/c.mass)^(3/5:ℝ) > (1+ε)*u}
  let Q (u : ℝ) := pullOp x.J (x.D.energy.P (Iic (c.mass*u)))
  have hfixed : Tendsto (fun u => ‖K u * M.fixed * Q u‖) atTop (𝓝 0) :=
    sharp_fixedAllRows_physical_of_narrow hε C
  have hcomp : Tendsto (fun u => ‖K u * (1 - M.fixed) * Q u‖) atTop (𝓝 0) := complement
  change Tendsto (fun u => ‖K u * Q u‖) atTop (𝓝 0)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) (by simpa using hfixed.add hcomp)
  have hsplit : K u * Q u = K u * M.fixed * Q u + K u * (1 - M.fixed) * Q u := by
    rw [mul_sub, mul_one, sub_mul]
    abel
  rw [hsplit]
  exact norm_add_le _ _

/-- Supply the actual sharp-price clause used by the calibrated fixed-data assembly. -/
theorem sharpPricesOfComplement
    (C : Compression M)
    (complement : ∀ ε > (0:ℝ), sharpComplementLimit M ε)
    {lower upper : ℝ} (hlower : 0 < lower) (hupper : 0 < upper)
    (lowerForm : ∀ v : x.H.E,
      kineticMean x v (fun d => min d (d^(3/5:ℝ))) ≤ ENNReal.ofReal lower *
        (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law (x.J v)))
    (upperForm : ∀ v : x.H.E,
      (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law (x.J v)) ≤
        ENNReal.ofReal upper * kineticMean x v id) :
    sharpPrices x p := by
  have hmax : 0 < max lower upper :=
    (lt_min hlower hupper).trans_le ((min_le_left _ _).trans (le_max_left _ _))
  refine ⟨⟨max lower upper, hmax, fun v => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (lowerForm v).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) bot_le)
  · exact (upperForm v).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) bot_le)
  · exact fun ε hε => sharpLimitOfComplement hε C (complement ε hε)

private def momentSymbol (a : ℝ) : ℂ := (Real.sqrt a : ℂ)

private theorem momentSymbol_ofReal (a : ℝ) :
    ENNReal.ofReal (‖momentSymbol a‖ ^ 2) = ENNReal.ofReal a := by
  rw [momentSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a)]
  rcases le_or_gt 0 a with ha | ha
  · rw [Real.sq_sqrt ha]
  · simp [Real.sqrt_eq_zero_of_nonpos ha.le, ENNReal.ofReal_eq_zero.mpr ha.le]

private def spectralMoment {H : Hilbert} (A : Spectrum H) (f : ℝ → ℝ) (v : H.E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (f e) ∂A.law v

private theorem momentSymbol_measurable {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun e => momentSymbol (f e)) :=
  Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hf)

private theorem spectralMoment_graphNorm {H : Hilbert} (A : Spectrum H) {f : ℝ → ℝ}
    (hf : Measurable f) {v w : H.E} (hg : Graph (A.mult (fun e => momentSymbol (f e))) v w) :
    spectralMoment A f v = ENNReal.ofReal (‖w‖ ^ 2) := by
  have hm := momentSymbol_measurable hf
  calc
    _ = ∫⁻ e, ENNReal.ofReal (‖momentSymbol (f e)‖ ^ 2) ∂A.law v :=
      lintegral_congr (fun e => (momentSymbol_ofReal (f e)).symm)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((A.domain _ hm _).mp hg.choose)
        (ae_of_all _ fun _ => sq_nonneg _), ← graphNorm A hm hg]

private theorem spectralMoment_graphExists {H : Hilbert} (A : Spectrum H) {f : ℝ → ℝ}
    (hf : Measurable f) {v : H.E} (hfin : spectralMoment A f v ≠ ⊤) :
    ∃ w, Graph (A.mult (fun e => momentSymbol (f e))) v w := by
  have hm := momentSymbol_measurable hf
  apply QG.Spectral.graphExists.mp ((A.domain _ hm _).mpr ?_)
  refine (lintegral_ofReal_ne_top_iff_integrable (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _)).mp ?_
  simpa only [momentSymbol_ofReal, spectralMoment] using hfin

/-- An inequality of extended spectral moments on the source generator domain
extends to all vectors with the same positive constant. -/
private theorem spectralMoment_le_of_operatorCore {H K : Hilbert} (A : Spectrum H)
    (B : Spectrum K) (U : Between H K) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C : ℝ} (hC : 0 < C)
    (hcore : ∀ v ∈ A.operator.domain,
      spectralMoment B g (U v) ≤ ENNReal.ofReal C * spectralMoment A f v) (v : H.E) :
    spectralMoment B g (U v) ≤ ENNReal.ofReal C * spectralMoment A f v := by
  by_cases hfin : spectralMoment A f v = ⊤
  · rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hC))]
    exact le_top
  obtain ⟨w, hw⟩ := spectralMoment_graphExists A hf hfin
  have hsrc := momentSymbol_measurable hf
  have htgt := momentSymbol_measurable hg
  have hgraphCore := QG.Spectral.domainCore A freqMeas hsrc
  have hclosed := QG.Spectral.multClosed B htgt
  have hbound : ∀ y ∈ A.operator.domain, ∀ z,
      Graph (A.mult (fun e => momentSymbol (f e))) y z →
        ∃ t, Graph (B.mult (fun e => momentSymbol (g e))) (U y) t ∧
          ‖t‖ ≤ Real.sqrt C * ‖z‖ := by
    intro y hy z hz
    have hle := hcore y hy
    rw [spectralMoment_graphNorm A hf hz] at hle
    have hfinite : ENNReal.ofReal C * ENNReal.ofReal (‖z‖ ^ 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    obtain ⟨t, ht⟩ := spectralMoment_graphExists B hg (ne_top_of_le_ne_top hfinite hle)
    refine ⟨t, ht, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_⟩
    rw [spectralMoment_graphNorm B hg ht, ← ENNReal.ofReal_mul hC.le] at hle
    rw [mul_pow, Real.sq_sqrt hC.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (sq_nonneg _))).mp hle
  obtain ⟨z, hz, hn⟩ := QG.Spectral.extendGraphBound hgraphCore hclosed U
    (Real.sqrt_nonneg _) hbound hw
  rw [spectralMoment_graphNorm A hf hw, spectralMoment_graphNorm B hg hz, ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  have hn₂ := pow_le_pow_left₀ (norm_nonneg _) hn 2
  simpa only [mul_pow, Real.sq_sqrt hC.le] using hn₂

/-- Assemble the calibrated price clause using the exact normalized form
inequalities on their respective source generator domains. -/
theorem sharpPricesOfOperatorCore
    (C : Compression M)
    (complement : ∀ ε > (0:ℝ), sharpComplementLimit M ε)
    {lower upper : ℝ} (hlower : 0 < lower) (hupper : 0 < upper)
    (lowerForm : ∀ v : x.H.E, x.J v ∈ x.D.energy.operator.domain →
      kineticMean x v (fun d => min d (d^(3/5:ℝ))) ≤ ENNReal.ofReal lower *
        (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law (x.J v)))
    (upperForm : ∀ v : x.H.E, v ∈ x.F.energy.operator.domain →
      (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law (x.J v)) ≤
        ENNReal.ofReal upper * kineticMean x v id) :
    sharpPrices x p := by
  let E (d : ℝ) := d / c.mass
  let E₀ (d : ℝ) := min (E d) (E d ^ (3/5:ℝ))
  have hE : Measurable E := measurable_id.div_const _
  have hE₀ : Measurable E₀ := hE.min (hE.pow_const _)
  refine sharpPricesOfComplement C complement hlower hupper ?_ ?_
  · have hc : ∀ u ∈ x.D.energy.operator.domain,
        spectralMoment x.F.energy E₀ (unitaryOp x.J.symm u) ≤
          ENNReal.ofReal lower * spectralMoment x.D.energy E u := by
      intro u hu
      change kineticMean x (x.J.symm u) (fun d => min d (d^(3/5:ℝ))) ≤
        ENNReal.ofReal lower * (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law u)
      have hu' : x.J (x.J.symm u) ∈ x.D.energy.operator.domain := by
        rw [x.J.apply_symm_apply]
        exact hu
      simpa only [x.J.apply_symm_apply] using lowerForm (x.J.symm u) hu'
    intro v
    have hv := spectralMoment_le_of_operatorCore x.D.energy x.F.energy (unitaryOp x.J.symm)
      hE hE₀ hlower hc (x.J v)
    change kineticMean x (x.J.symm (x.J v)) (fun d => min d (d^(3/5:ℝ))) ≤
      ENNReal.ofReal lower * (∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law (x.J v)) at hv
    simpa only [x.J.symm_apply_apply] using hv
  · exact spectralMoment_le_of_operatorCore x.F.energy x.D.energy (unitaryOp x.J)
      hE hE hupper upperForm

end QG.Scalar.Binding
