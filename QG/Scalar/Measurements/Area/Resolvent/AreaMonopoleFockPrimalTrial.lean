import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarPrimalSine

/-! The literal bounded ordinary Weyl lower trial, with a positive time cutoff. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private D D_neg fockWeyl_eq from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private phaseLp phaseLp_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private weylSpan_mem_generated from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockGraphCore
open private inverse_sinh_integrable from QG.Scalar.Measurements.Area.Resolvent.AreaScalarPrimalSine
open private dualFourier cis_add_values dualFourier_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private def primalWeight (τ : ℝ) (r : ℝ) : ℝ :=
  (Ioi τ).indicator (fun r => (Real.sinh (Real.pi*r))⁻¹) r

private def primalKernel (s τ r : ℝ) : ℂ :=
  (cis (-(Real.log s)*r) / (2 * Complex.I)) *
    ((primalWeight τ r : ℂ) - (primalWeight τ (-r) : ℂ))

private theorem weight_integrable {τ : ℝ} (hτ : 0 < τ) :
    Integrable (primalWeight τ) volume :=
  integrable_indicator_iff measurableSet_Ioi |>.mpr (inverse_sinh_integrable hτ)

private theorem weight_reflect_integrable {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun r => primalWeight τ (-r)) volume :=
  (weight_integrable hτ).comp_neg

private theorem primalKernel_integrable (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (primalKernel s τ) volume := by
  have hw := (Complex.ofRealCLM.integrable_comp (weight_integrable hτ)).sub
    (Complex.ofRealCLM.integrable_comp (weight_reflect_integrable hτ))
  have hphase : Continuous (fun r : ℝ => cis (-(Real.log s)*r) / (2 * Complex.I)) := by
    unfold cis
    fun_prop
  unfold primalKernel
  refine hw.bdd_mul (c := 1) hphase.aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [norm_div, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _]
  norm_num

private theorem ordinary_weyl_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (v : x.H.E) :
    Continuous (fun r => D B t (areaMonopoleFockRealOrbit B t u r) v) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let a (r : ℝ) : AreaMonopoleOneBody B t := areaMonopoleFockRealOrbit B t u r
  let f (r : ℝ) := frameRep (a r)
  have hf (r : ℝ) := areaMonopoleFockAmp_valid B t (a r)
  have hc : Continuous (fun r => ampLp (f r)) := by
    have he (r : ℝ) : ampLp (f r) = (a r : RealFrameAmbient) :=
      frameRep_ext (frameRep_ampLp (hf r))
    simp_rw [he]
    exact continuous_subtype_val.comp (U.continuous.comp (phaseLp_continuous (U.symm u)))
  change Continuous (fun r => x.F.D (f r) v)
  have he (r : ℝ) : x.F.D (f r) = (faceFockSectors x.F).displacement (f r) :=
    fockWeyl_eq (hf r)
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro r
  exact (faceFockSectors x.F).displacement_tendsto hf (hf r) (hc.tendsto r) v

private theorem ordinary_inverse_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (v : x.H.E) :
    Continuous (fun r => (D B t (areaMonopoleFockRealOrbit B t u r)).symm v) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let a (r : ℝ) : AreaMonopoleOneBody B t := -↑(areaMonopoleFockRealOrbit B t u r)
  let f (r : ℝ) := frameRep (a r)
  have hf (r : ℝ) := areaMonopoleFockAmp_valid B t (a r)
  have hc : Continuous (fun r => ampLp (f r)) := by
    have he (r : ℝ) : ampLp (f r) = (a r : RealFrameAmbient) :=
      frameRep_ext (frameRep_ampLp (hf r))
    simp_rw [he]
    exact continuous_subtype_val.comp (U.continuous.comp (phaseLp_continuous (U.symm u))).neg
  simp_rw [D_neg]
  change Continuous (fun r => x.F.D (f r) v)
  have he (r : ℝ) : x.F.D (f r) = (faceFockSectors x.F).displacement (f r) :=
    fockWeyl_eq (hf r)
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro r
  exact (faceFockSectors x.F).displacement_tendsto hf (hf r) (hc.tendsto r) v

private def ordinaryWeightedPrimal (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) : Op x.H :=
  areaWeightedOrbit (fun r => D B t (areaMonopoleFockRealOrbit B t u r))
    (fun v => (ordinary_weyl_continuous B t u v).aestronglyMeasurable)
    (primalKernel s τ) (primalKernel_integrable s hτ)

/-- The bounded operator inside the right multiplication by the original
ordinary Weyl adjoint in the Volume III lower trial. -/
def areaMonopoleFockPrimalZ (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) (τ : ℝ) : Op x.H :=
  (1/2 : ℂ) • unitaryOp (D B t u) +
    if hτ : 0 < τ then ordinaryWeightedPrimal B t u s hτ else 0

/-- The ordinary lower trial in the normalized relative-column supremum. -/
def areaMonopoleFockPrimalTrial (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s τ : ℝ) : Op x.H :=
  areaMonopoleFockPrimalZ B t u s τ * (unitaryOp (D B t u)).adjoint

private theorem ordinary_weyl_mem (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    unitaryOp (D B t u) ∈ generated (areaMonopoleOrdinaryWeyls B t) :=
  weylSpan_mem_generated B t (Submodule.subset_span ⟨u, rfl⟩)

private theorem ordinary_weyl_adjoint_mem (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    (unitaryOp (D B t u)).adjoint ∈ generated (areaMonopoleOrdinaryWeyls B t) := by
  rw [show (unitaryOp (D B t u)).adjoint = unitaryOp (D B t u).symm from
    (D B t u).adjoint_eq_symm, D_neg]
  exact ordinary_weyl_mem B t (-u)

/-- Both the weighted orbit and the Weyl factor lie in the original ordinary
scalar double commutant. -/
theorem areaMonopoleFockPrimalTrial_mem (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s τ : ℝ) :
    areaMonopoleFockPrimalTrial B t u s τ ∈ generated (areaMonopoleOrdinaryWeyls B t) := by
  intro T hT
  have hu := ordinary_weyl_mem B t u T hT
  have ha := ordinary_weyl_adjoint_mem B t u T hT
  refine ((hu.smul_left (1/2 : ℂ)).add_left ?_).mul_left ha
  split_ifs with hτ
  · exact areaWeightedOrbit_commute _ _ _ _ T (fun r => ordinary_weyl_mem B t _ T hT)
  · exact Commute.zero_left T


/-- The real cutoff multiplier on the original ordinary vacuum column. -/
def areaMonopoleFockPrimalMultiplier (s τ q : ℝ) : ℝ :=
  1/2 + ∫ r in Ioi τ, Real.sin ((q - Real.log s)*r) / Real.sinh (Real.pi*r)

private theorem cis_sub_neg (a : ℝ) :
    cis a - cis (-a) = (2 * Complex.I) * (Real.sin a : ℂ) := by
  have he (t : ℝ) : cis t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [cis, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he, he, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem integral_neg_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ r, f (-r)) = ∫ r, f r :=
  (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

private theorem primalKernel_fourier (s q : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    dualFourier (primalKernel s τ) q =
      ((areaMonopoleFockPrimalMultiplier s τ q - 1/2 : ℝ) : ℂ) := by
  let a := q-Real.log s
  let F (r : ℝ) := (primalWeight τ r : ℂ) * (cis (a*r) / (2 * Complex.I))
  let G (r : ℝ) := (primalWeight τ r : ℂ) * (cis (-(a*r)) / (2 * Complex.I))
  have hInt (z : ℝ) : Integrable (fun r => (primalWeight τ r : ℂ) *
      (cis (z*r) / (2 * Complex.I))) volume := by
    have hw := Complex.ofRealCLM.integrable_comp (weight_integrable hτ)
    refine hw.mul_bdd (c := 1) (by unfold cis; fun_prop)
      (ae_of_all _ fun r => ?_)
    rw [norm_div, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _]
    norm_num
  have hF : Integrable F volume := hInt a
  have hG : Integrable G volume := by
    simpa only [G, neg_mul] using hInt (-a)
  have he (r : ℝ) : primalKernel s τ r * cis (q*r) = F r - G (-r) := by
    have hphase : cis (-(Real.log s)*r) * cis (q*r) = cis (a*r) := by
      rw [← cis_add_values]
      congr 1
      dsimp [a]
      ring
    unfold primalKernel F G
    rw [mul_neg, neg_neg, ← hphase]
    ring
  have hFG (r : ℝ) : F r - G r =
      ((Ioi τ).indicator (fun r => Real.sin (a*r) / Real.sinh (Real.pi*r)) r : ℂ) := by
    have hd : 2 * Complex.I ≠ 0 := by simp
    unfold F G primalWeight
    by_cases hr : r ∈ Ioi τ
    · rw [indicator_of_mem hr, indicator_of_mem hr, ← mul_sub, ← sub_div, cis_sub_neg]
      rw [mul_div_cancel_left₀ _ hd, Complex.ofReal_inv]
      ring
    · simp [indicator_of_notMem hr]
  unfold dualFourier
  simp_rw [he]
  rw [integral_sub hF hG.comp_neg, integral_neg_real, ← integral_sub hF hG]
  simp_rw [hFG]
  rw [integral_indicator measurableSet_Ioi]
  simp_rw [← Complex.ofReal_div]
  rw [integral_complex_ofReal]
  congr 1
  unfold areaMonopoleFockPrimalMultiplier a
  ring

private theorem primal_multiplier_continuous (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (areaMonopoleFockPrimalMultiplier s τ) := by
  have hc := (Complex.continuous_re.comp (dualFourier_continuous
    (primalKernel_integrable s hτ))).add (continuous_const (y := (1/2 : ℝ)))
  convert hc using 1
  funext q
  change _ = (dualFourier (primalKernel s τ) q).re + 1/2
  rw [primalKernel_fourier s q hτ, Complex.ofReal_re, sub_add_cancel]

private theorem primal_multiplier_bound (s q : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖areaMonopoleFockPrimalMultiplier s τ q‖ ≤ 3/2 := by
  unfold areaMonopoleFockPrimalMultiplier
  exact (norm_add_le _ _).trans (by
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), Real.norm_eq_abs]
    linarith [areaScalarPrimal_sine_cutoff_bound hτ (q - Real.log s)])

private theorem primal_multiplier_one_sub_bound (s q : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖1 - areaMonopoleFockPrimalMultiplier s τ q‖ ≤ 5/2 := by
  refine (norm_sub_le ..).trans ?_
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  linarith [primal_multiplier_bound s q hτ]

private theorem primal_multiplier_tendsto {s : ℝ} (hs : 0 < s) (q : ℝ) :
    Tendsto (fun τ => areaMonopoleFockPrimalMultiplier s τ q) (𝓝[>] (0 : ℝ))
      (𝓝 (areaMonopoleFockResolventMultiplier s q)) := by
  have h := (areaScalarPrimal_sine_cutoff_tendsto (q - Real.log s)).const_add (1/2)
  change Tendsto (fun τ => 1/2 + ∫ r in Ioi τ, Real.sin ((q-Real.log s)*r) / Real.sinh (Real.pi*r))
    _ _
  convert h using 1
  congr 1
  unfold areaMonopoleFockResolventMultiplier
  rw [Real.tanh_eq]
  let a := (q-Real.log s)/2
  have h₁ : Real.exp (-a) = s * Real.exp (-q) * Real.exp a := by
    rw [← Real.exp_log hs, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  change _ = 1/2 + (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) / 2
  rw [h₁]
  field_simp [show 0 < 1 + s * Real.exp (-q) by positivity,
    show 0 < Real.exp a + s * Real.exp (-q) * Real.exp a by positivity]
  ring


/-- The whole-line kernel splits into the two literal positive-time Weyl
integrals, with the conjugate phases at the two real modular orbit labels. -/
theorem areaMonopoleFockPrimalZ_apply (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : x.H.E) :
    let V (r : ℝ) := x.F.D (frameRep (areaMonopoleFockRealOrbit B t u r : AreaMonopoleOneBody B t))
    areaMonopoleFockPrimalZ B t u s τ w =
      (1/2 : ℂ) • x.F.D (frameRep (u : AreaMonopoleOneBody B t)) w +
      (∫ r in Ioi τ,
        (cis (-(Real.log s)*r) / (2 * Complex.I * (Real.sinh (Real.pi*r) : ℂ))) • V r w) -
      (∫ r in Ioi τ,
        (cis (Real.log s*r) / (2 * Complex.I * (Real.sinh (Real.pi*r) : ℂ))) • V (-r) w) := by
  intro V
  let A (b r : ℝ) : ℂ := cis (-(Real.log s)*(b*r)) /
    (2 * Complex.I * (Real.sinh (Real.pi*r) : ℂ))
  let F (b r : ℝ) := (Ioi τ).indicator (fun z => A b z • V (b*z) w) r
  have hi (b : ℝ) : Integrable (F b) volume := by
    apply integrable_indicator_iff measurableSet_Ioi |>.mpr
    refine ((inverse_sinh_integrable hτ).const_mul (‖w‖ / 2)).mono' ?_ ?_
    · have hA : Measurable (A b) := by
        unfold A
        exact (show Measurable (fun r : ℝ => cis (-Real.log s * (b*r))) by unfold cis; fun_prop).div
          (show Measurable (fun r : ℝ => (2 : ℂ) * Complex.I * (Real.sinh (Real.pi*r) : ℂ)) by fun_prop)
      exact hA.aestronglyMeasurable.smul ((ordinary_weyl_continuous B t u w).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hsin : 0 < Real.sinh (Real.pi*r) := Real.sinh_pos_iff.mpr
        (mul_pos Real.pi_pos (hτ.trans hr))
      rw [norm_smul, (V _).norm_map]
      unfold A
      rw [norm_div, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hsin.le, Complex.norm_I]
      norm_num
      ring_nf
      exact le_rfl
  have he (r : ℝ) : primalKernel s τ r • V r w = F 1 r - F (-1) (-r) := by
    have hf (b z : ℝ) : F b z =
        ((cis (-Real.log s * (b*z)) / (2*Complex.I)) * (primalWeight τ z : ℂ)) • V (b*z) w := by
      by_cases hz : z ∈ Ioi τ
      · unfold F primalWeight A
        rw [indicator_of_mem hz, indicator_of_mem hz, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
        ring_nf
      · simp [F, primalWeight, indicator_of_notMem hz]
    rw [hf, hf, one_mul, neg_one_mul, neg_neg]
    unfold primalKernel
    rw [mul_sub, sub_smul]
  rw [areaMonopoleFockPrimalZ, dite_eq_left hτ]
  change (1/2 : ℂ) • D B t u w + (∫ r, primalKernel s τ r • V r w) = _
  simp_rw [he]
  rw [integral_sub (hi 1) (hi (-1)).comp_neg, integral_neg_real]
  unfold F
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  simp only [A, one_mul, mul_neg, neg_mul, neg_neg]
  change _ + (_ - _) = _ + _ - _
  abel

end QG.Scalar.Laboratory
