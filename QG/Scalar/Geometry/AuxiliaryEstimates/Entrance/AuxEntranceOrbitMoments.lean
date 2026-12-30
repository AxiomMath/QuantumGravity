import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxGraphInterchange
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Frequency moments recovered from a smooth orbit in the priced modal graph. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.ScalarModel QG.Canonical
open private harmonicLp_enorm from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxGraphInterchange

private theorem cis_hasDerivAt (z t : ℝ) :
    HasDerivAt (fun y => cis (z*y)) (Complex.I * z * cis (z*t)) t := by
  have h := (hasDerivAt_const_mul (x := t) z).ofReal_comp
  simpa only [cis,mul_comm (Complex.exp _)] using (h.const_mul Complex.I).cexp

/-- Differentiation in the Banach space of classes determines the a.e.
pointwise derivative of a scalar orbit whenever the latter exists. -/
private theorem lp_derivative_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : ℝ → Lp ℂ p (volume : Measure Space3)} {V : Lp ℂ p (volume : Measure Space3)}
    {u : ℝ → Space3 → ℂ} {v : Space3 → ℂ} {t : ℝ}
    (hU : HasDerivAt U V t) (hu : ∀ s, (U s : Space3 → ℂ) =ᵐ[volume] u s)
    (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t) :
    (V : Space3 → ℂ) =ᵐ[volume] v := by
  let δ (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let T (n : ℕ) := t + δ n
  have hT : Tendsto T atTop (𝓝[≠] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [T,add_zero] using tendsto_const_nhds.add hδ
    · apply Eventually.of_forall
      intro n
      have hdn : δ n ≠ 0 := by dsimp [δ]; positivity
      simp only [T,mem_compl_iff,mem_singleton_iff,add_eq_left]
      exact hdn
  have hLp : Tendsto (fun n => slope U t (T n)) atTop (𝓝 V) := hU.tendsto_slope.comp hT
  obtain ⟨φ,hφ,hLim⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hphi : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hAe (n : ℕ) :
      ((slope U t (T n) : Lp ℂ p volume) : Space3 → ℂ) =ᵐ[volume]
        fun x => slope (fun s => u s x) t (T n) := by
    have hsm := Lp.coeFn_smul ((T n - t)⁻¹) (U (T n) - U t)
    have hsub := Lp.coeFn_sub (U (T n)) (U t)
    filter_upwards [hsm,hsub,hu (T n),hu t] with x hx hs h₁ h₂
    simp only [slope_def_module] at *
    rw [hx]
    change (T n - t)⁻¹ • ((U (T n) - U t) x) = _
    rw [hs]
    change (T n - t)⁻¹ • ((U (T n)) x - (U t) x) = _
    rw [h₁,h₂]
  filter_upwards [hLim, ae_all_iff.mpr hAe] with x hx hall
  have hv' := (hv x).tendsto_slope.comp (hT.comp hphi)
  have hEq (n : ℕ) :
      (slope U t (T (φ n)) : Lp ℂ p volume) x =
        slope (fun s => u s x) t (T (φ n)) := hall (φ n)
  exact tendsto_nhds_unique hx (hv'.congr fun n => (hEq n).symm)

private theorem iteratedDeriv_harmonic_orbit_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : ℝ → HarmonicLp p} (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    {freq : ℤ → Space3 → ℝ} {f : ℤ → Space3 → ℂ}
    (hRep : ∀ t l, (F t l : Space3 → ℂ) =ᵐ[volume] fun x => cis (freq l x * t) * f l x) :
    ∀ n t l, (iteratedDeriv n F t l : Space3 → ℂ) =ᵐ[volume] fun x =>
      cis (freq l x * t) * (Complex.I * (freq l x : ℂ))^n * f l x := by
  intro n
  induction n with
  | zero =>
    intro t l
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hRep t l
  | succ n ih =>
    intro t l
    let L : HarmonicLp p →L[ℝ] Lp ℂ p (volume : Measure Space3) := lp.evalCLM ℝ _ 1 l
    have hd : HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n+1) F t) t := by
      rw [iteratedDeriv_succ]
      have hn : (n : ℕ∞ω) < (∞ : ℕ∞ω) :=
        ENat.natCast_lt_of_coe_top_le_withTop le_rfl n
      exact (hF.differentiable_iteratedDeriv n hn t).hasDerivAt
    apply lp_derivative_ae (L.hasFDerivAt.comp_hasDerivAt t hd) (fun s => ih s l)
    intro x
    have hc := (cis_hasDerivAt (freq l x) t).mul_const
      ((Complex.I * (freq l x : ℂ))^n * f l x)
    convert hc using 1
    · ext s
      ring
    · rw [pow_succ]
      ring

/-- The graph derivative traces retain their original harmonic ℓ¹ summation
and the original spatial (L^p) norm after multiplying by any fixed power
of the translation frequency. -/
theorem harmonic_frequency_moment_of_smooth_orbit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : ℝ → HarmonicLp p} (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    {freq : ℤ → Space3 → ℝ} {f : ℤ → Space3 → ℂ} (hfreq : ∀ l, Measurable (freq l))
    (hRep : ∀ t l, (F t l : Space3 → ℂ) =ᵐ[volume] fun x => cis (freq l x * t) * f l x)
    (n : ℕ) :
    (∑' l : ℤ, eLpNorm (fun x => (freq l x : ℂ)^n * f l x) p volume) < (∞ : ℝ≥0∞) := by
  let g := iteratedDeriv n F 0
  have hEq (l : ℤ) :
      eLpNorm (fun x => (freq l x : ℂ)^n * f l x) p volume = ‖g l‖ₑ := by
    rw [Lp.enorm_def]
    have he := iteratedDeriv_harmonic_orbit_ae hF hRep n 0 l
    have hNorm : ∀ᵐ x ∂volume, ‖(freq l x : ℂ)^n * f l x‖ = ‖g l x‖ := by
      filter_upwards [he] with x hx
      rw [show g l x = _ from hx]
      simp [cis,norm_pow]
    have hf (l : ℤ) : AEStronglyMeasurable (f l) volume := by
      refine (Lp.aestronglyMeasurable (F 0 l)).congr ?_
      simpa [cis] using hRep 0 l
    exact eLpNorm_congr_norm_ae ((Complex.continuous_ofReal.measurable.comp (hfreq l)).pow_const n
      |>.aestronglyMeasurable.mul (hf l)) (Lp.aestronglyMeasurable _) hNorm
  simp_rw [hEq]
  rw [harmonicLp_enorm]
  exact enorm_lt_top

end QG.Scalar.Geometry.AuxiliaryPrice
