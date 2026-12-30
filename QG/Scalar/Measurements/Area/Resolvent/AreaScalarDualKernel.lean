import QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The scalar Fourier weight in the upper commutant trial of Volume III. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Witness QG.Boson QG.Canonical.Null
open scoped Topology

namespace QG.Scalar.Laboratory

private def areaDualDensity (t : ℝ) : ℝ := (2 * Real.cosh (Real.pi * t))⁻¹

private theorem areaDualDensity_nonneg (t : ℝ) : 0 ≤ areaDualDensity t :=
  inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.cosh_pos _).le)

private theorem areaDualDensity_le_exp_pos (t : ℝ) :
    areaDualDensity t ≤ Real.exp (Real.pi * t) := by
  unfold areaDualDensity
  rw [Real.cosh_eq, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [Real.exp_neg, inv_inv] using
    inv_anti₀ (Real.exp_pos (-(Real.pi * t)))
      (le_add_of_nonneg_left (Real.exp_pos (Real.pi * t)).le)

private theorem areaDualDensity_le_exp_neg (t : ℝ) :
    areaDualDensity t ≤ Real.exp (-Real.pi * t) := by
  unfold areaDualDensity
  rw [Real.cosh_eq, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), neg_mul]
  simpa only [Real.exp_neg] using
    inv_anti₀ (Real.exp_pos (Real.pi * t))
      (le_add_of_nonneg_right (Real.exp_pos (-(Real.pi * t))).le)

private theorem areaDualDensity_integrable : Integrable areaDualDensity volume := by
  rw [← integrableOn_univ, ← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ), integrableOn_union]
  have hm : Continuous areaDualDensity := by
    unfold areaDualDensity
    exact (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).inv₀
      fun _ => (mul_pos (by norm_num) (Real.cosh_pos _)).ne'
  have hleft := integrableOn_exp_mul_Iic Real.pi_pos 0
  have hright := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0
  constructor
  · refine hleft.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    simpa only [Real.norm_of_nonneg (areaDualDensity_nonneg t)] using areaDualDensity_le_exp_pos t
  · refine hright.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    simpa only [Real.norm_of_nonneg (areaDualDensity_nonneg t)] using areaDualDensity_le_exp_neg t

private def areaDualPrimitive (t : ℝ) : ℝ :=
  (Real.pi)⁻¹ * Real.arctan (Real.exp (Real.pi * t))

private theorem areaDualPrimitive_deriv (t : ℝ) :
    HasDerivAt areaDualPrimitive (areaDualDensity t) t := by
  have h := (((hasDerivAt_id t).const_mul Real.pi).exp.arctan).const_mul Real.pi⁻¹
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    unfold areaDualDensity
    rw [Real.cosh_eq, Real.exp_neg]
    have he := (Real.exp_pos (Real.pi * t)).ne'
    field_simp [Real.pi_ne_zero, he]
    ring

private theorem areaDualDensity_integral : (∫ t, areaDualDensity t) = 1 / 2 := by
  have ht₀ : Tendsto (fun t : ℝ => Real.pi * t) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos Real.pi_pos).mpr tendsto_id
  have ht₁ : Tendsto (fun t : ℝ => Real.pi * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr tendsto_id
  have hl₀ : Tendsto areaDualPrimitive atBot (𝓝 (Real.pi⁻¹ * Real.arctan 0)) :=
    ((Real.continuous_arctan.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp ht₀))).const_mul _
  have hl₁ : Tendsto areaDualPrimitive atTop (𝓝 (Real.pi⁻¹ * (Real.pi / 2))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Real.tendsto_exp_atTop.comp ht₁)).const_mul _
  rw [integral_of_hasDerivAt_of_tendsto areaDualPrimitive_deriv areaDualDensity_integrable hl₀ hl₁,
    Real.arctan_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- The phase is `exp(-it log(s))` and its scalar mass is `√s/2`. -/
def areaScalarDualKernel (s t : ℝ) : ℂ :=
  (↑(Real.sqrt s * areaDualDensity t) : ℂ) *
    Complex.exp ((↑(-t * Real.log s) : ℂ) * Complex.I)

theorem areaScalarDualKernel_norm (s t : ℝ) :
    ‖areaScalarDualKernel s t‖ = Real.sqrt s * areaDualDensity t := by
  rw [areaScalarDualKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (areaDualDensity_nonneg _))]

theorem areaScalarDualKernel_integrable (s : ℝ) :
    Integrable (areaScalarDualKernel s) volume := by
  refine (areaDualDensity_integrable.const_mul (Real.sqrt s)).mono' ?_
    (ae_of_all _ fun t => (areaScalarDualKernel_norm s t).le)
  have h : Continuous (areaScalarDualKernel s) := by
    unfold areaScalarDualKernel areaDualDensity
    have hden : Continuous fun t : ℝ => (2 * Real.cosh (Real.pi * t))⁻¹ :=
      (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).inv₀
        fun _ => (mul_pos (by norm_num) (Real.cosh_pos _)).ne'
    exact (Complex.continuous_ofReal.comp (continuous_const.mul hden)).mul (by fun_prop)
  exact h.aestronglyMeasurable

theorem areaScalarDualKernel_integral_norm (s : ℝ) :
    (∫ t, ‖areaScalarDualKernel s t‖) = Real.sqrt s / 2 := by
  simp_rw [areaScalarDualKernel_norm, integral_const_mul, areaDualDensity_integral, div_eq_mul_inv,
    one_mul]

/-- A local Weyl error bound on the time range `(-T,T]` extends to the
whole kernel integral using the trivial distance bound for unit vectors. -/
theorem areaScalarDualKernel_error_le (d : ℝ → ℝ) (T : ℝ) {η : ℝ}
    (hd : AEStronglyMeasurable d volume) (hη : 0 ≤ η)
    (hunit : ∀ t, 0 ≤ d t ∧ d t ≤ 2)
    (hlocal : ∀ t ∈ Ioc (-T) T, d t ≤ η) :
    (∫ t, ‖areaScalarDualKernel 1 t‖ * d t) ≤
      η / 2 + 4 * Real.exp (-(Real.pi * T)) / Real.pi := by
  simp_rw [areaScalarDualKernel_norm, Real.sqrt_one, one_mul]
  let l (t : ℝ) := 2 * Real.exp (Real.pi * t)
  let r (t : ℝ) := 2 * Real.exp (-Real.pi * t)
  have hl : IntegrableOn l (Iic (-T)) := (integrableOn_exp_mul_Iic Real.pi_pos _).const_mul 2
  have hr : IntegrableOn r (Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) _).const_mul 2
  have hli := (integrable_indicator_iff measurableSet_Iic).2 hl
  have hri := (integrable_indicator_iff measurableSet_Ioi).2 hr
  have hprod : Integrable (fun t => areaDualDensity t * d t) volume := by
    refine (areaDualDensity_integrable.mul_const 2).mono' (areaDualDensity_integrable.aestronglyMeasurable.mul hd)
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (areaDualDensity_nonneg t) (hunit t).1)]
    exact mul_le_mul_of_nonneg_left (hunit t).2 (areaDualDensity_nonneg t)
  calc
    _ ≤ ∫ t, η * areaDualDensity t + (Iic (-T)).indicator l t + (Ioi T).indicator r t := by
      apply integral_mono hprod (((areaDualDensity_integrable.const_mul η).add hli).add hri)
      intro t
      change areaDualDensity t * d t ≤
        η * areaDualDensity t + (Iic (-T)).indicator l t + (Ioi T).indicator r t
      have hn := mul_nonneg hη (areaDualDensity_nonneg t)
      have h₂ := mul_le_mul_of_nonneg_left (hunit t).2 (areaDualDensity_nonneg t)
      by_cases ht : t ≤ -T
      · rw [indicator_of_mem (show t ∈ Iic (-T) from ht)]
        have he := mul_le_mul_of_nonneg_left (areaDualDensity_le_exp_pos t) (by norm_num : 0 ≤ (2 : ℝ))
        have hnon : 0 ≤ (Ioi T).indicator r t :=
          indicator_nonneg (fun u _ => mul_nonneg (by norm_num) (Real.exp_pos _).le) _
        dsimp [l]
        linarith
      · by_cases hu : t ≤ T
        · rw [indicator_of_notMem (show t ∉ Iic (-T) from ht), indicator_of_notMem (show t ∉ Ioi T from not_lt_of_ge hu)]
          simpa only [add_zero, mul_comm η] using
            mul_le_mul_of_nonneg_left (hlocal t ⟨lt_of_not_ge ht, hu⟩) (areaDualDensity_nonneg t)
        · rw [indicator_of_notMem (show t ∉ Iic (-T) from ht), indicator_of_mem (show t ∈ Ioi T from lt_of_not_ge hu)]
          have he := mul_le_mul_of_nonneg_left (areaDualDensity_le_exp_neg t) (by norm_num : 0 ≤ (2 : ℝ))
          dsimp [r]
          linarith
    _ = _ := by
      change (∫ t, ((fun x => η * areaDualDensity x) + (Iic (-T)).indicator l) t +
        (Ioi T).indicator r t) = _
      rw [integral_add ((areaDualDensity_integrable.const_mul η).add hli) hri]
      simp only [Pi.add_apply]
      rw [integral_add (areaDualDensity_integrable.const_mul η) hli,
        integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
        integral_const_mul, areaDualDensity_integral]
      unfold l r
      rw [integral_const_mul, integral_const_mul, integral_exp_mul_Iic Real.pi_pos,
        integral_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos), mul_neg, neg_mul]
      ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : QG.ScalarModel.Null.Band} {A : QG.ScalarModel.Null.Harmonics}

/-- Insert an exterior orbit in the physical Weyl law and integrate with
the exact scalar kernel. This produces the bounded operator on the
same physical interval algebra and the stated sharp kernel norm bound. -/
theorem areaScalarDual_commutant (w : Field x) (B : FlatInverse e A I)
    (S : Set QG.ScalarModel.Null.Species) {L : ℝ} (hL : 0 < L) (s : ℝ)
    (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t))
    (hExterior : ∀ t Y, QG.ScalarModel.Null.chosen S Y → QG.ScalarModel.Null.smoothList Y I.range →
      (pairAmp (f t) (B.test Y)).im = 0)
    (hCont : ∀ u : x.H.E, AEStronglyMeasurable (fun t => w.W (dilate L (f t)) u) volume) :
    ∃ C : Op x.H, C ∈ commutant (intervalAlgebra w B S L) ∧ ‖C‖ ≤ Real.sqrt s / 2 ∧
      ∀ u, C u = ∫ t, areaScalarDualKernel s t • w.W (dilate L (f t)) u := by
  let U t := w.W (dilate L (f t))
  let k := areaScalarDualKernel s
  let hk := areaScalarDualKernel_integrable s
  refine ⟨areaWeightedOrbit U hCont k hk, ?_, ?_, fun _ => rfl⟩
  · intro T hT
    exact areaWeightedOrbit_commute U hCont k hk T fun t =>
      areaExteriorWeyl_mem_commutant w B S hL (hf t) (hExterior t) T hT
  · exact (areaWeightedOrbit_norm_le U hCont k hk).trans_eq
      (areaScalarDualKernel_integral_norm s)

end QG.Scalar.Laboratory
