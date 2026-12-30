import QG.Scalar.Geometry.Normalization.PriorGaussianCarrierHigherOccupation
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! A common bound on the actual finite-carrier occupation moments. -/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry.PriorGaussian

open private labelGaussian labelGaussian_integral gaussianQuadratic gaussianQuadratic_continuous
  gaussianQuadratic_scale occupationParameter occupationParameter_analytic exp_rpow_eq
  from QG.Scalar.Geometry.Normalization.PriorGaussianCarrierHigherOccupation

private theorem occupationParameter_zero : occupationParameter 0 = 0 := by
  norm_num [occupationParameter]

private theorem label_mgf_interior {m : ℕ} {X : PhaseLabel m → ℝ}
    (hX : Measurable X) (hX₀ : ∀ z, 0 ≤ X z) {C : ℝ} (hC : 0 ≤ C)
    (hUpper : ∀ z, X z ≤ C * carrierRadius z) :
    0 ∈ interior (integrableExpSet X (labelGaussian m)) := by
  let δ := (2 * (C + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcoef : δ * C ≤ 1 / 2 := by
    dsimp only [δ]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with s hs
  change Integrable (fun z => Real.exp (s * X z)) (labelGaussian m)
  rw [labelGaussian, integrable_withDensity_iff_integrable_smul₀'
    gaussianWeylWeight_continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hw (z : PhaseLabel m) : 0 ≤ gaussianWeylWeight z := Real.exp_nonneg _
  have hMeas : Measurable (fun z : PhaseLabel m =>
      (ENNReal.ofReal (gaussianWeylWeight z)).toReal • Real.exp (s * X z)) := by
    simp_rw [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
    exact gaussianWeylWeight_continuous.measurable.mul ((measurable_const.mul hX).exp)
  refine (integrable_carrierGaussian (m := m) (a := 1 / 2) (by norm_num)).mono'
    hMeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [ENNReal.toReal_ofReal (hw z), smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (hw z) (Real.exp_nonneg _)),
    gaussianWeylWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hs.2.le (hX₀ z)
  have h₂ := mul_le_mul_of_nonneg_left (hUpper z) hδ.le
  have h₃ := mul_le_mul_of_nonneg_right hcoef (carrierRadius_nonneg z)
  nlinarith only [h₁, h₂, h₃]

private def radialMoment (m k : ℕ) : ℝ :=
  ∫ z : PhaseLabel m, carrierRadius z ^ k ∂labelGaussian m

private theorem radialMoment_nonneg (m k : ℕ) : 0 ≤ radialMoment m k :=
  integral_nonneg fun _ => pow_nonneg (carrierRadius_nonneg _) _

private theorem radialMoment_integrable (m k : ℕ) :
    Integrable (fun z : PhaseLabel m => carrierRadius z ^ k) (labelGaussian m) := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := carrierRadius) (μ := labelGaussian m) _ k
  have hm : Measurable (carrierRadius (m := m)) := by unfold carrierRadius; fun_prop
  exact label_mgf_interior hm carrierRadius_nonneg zero_le_one (fun z => by rw [one_mul])

private theorem norm_iteratedDeriv_label_mgf_le {m : ℕ} {X : PhaseLabel m → ℝ}
    (hX₀ : ∀ z, 0 ≤ X z) {C : ℝ} (hUpper : ∀ z, X z ≤ C * carrierRadius z)
    (hInterior : 0 ∈ interior (integrableExpSet X (labelGaussian m))) (k : ℕ) :
    ‖iteratedDeriv k (mgf X (labelGaussian m)) 0‖ ≤ C ^ k * radialMoment m k := by
  rw [iteratedDeriv_mgf_zero hInterior]
  change ‖∫ z, X z ^ k ∂labelGaussian m‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun z => pow_nonneg (hX₀ z) _)]
  have hi := integrable_pow_of_mem_interior_integrableExpSet hInterior k
  have hj := (radialMoment_integrable m k).const_mul (C ^ k)
  rw [radialMoment, ← integral_const_mul]
  apply integral_mono hi hj
  intro z
  change X z ^ k ≤ C ^ k * carrierRadius z ^ k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hX₀ z) (hUpper z) k

private def occupationPrefactor (m : ℕ) (u : ℝ) : ℝ :=
  ((1 - occupationParameter u) / Real.pi) ^ m

private theorem occupationPrefactor_analytic (m : ℕ) :
    AnalyticAt ℝ (occupationPrefactor m) 0 :=
  ((analyticAt_const.sub occupationParameter_analytic).div_const).pow m

private def occupationMgfExtension {m : ℕ} (X : PhaseLabel m → ℝ) : ℝ → ℝ :=
  occupationPrefactor m * (mgf X (labelGaussian m) ∘ occupationParameter)

private theorem occupationMgfExtension_analytic {m : ℕ} {X : PhaseLabel m → ℝ}
    (hInterior : 0 ∈ interior (integrableExpSet X (labelGaussian m))) :
    AnalyticAt ℝ (occupationMgfExtension X) 0 := by
  have hAt : AnalyticAt ℝ (mgf X (labelGaussian m)) (occupationParameter 0) := by
    rw [occupationParameter_zero]
    exact analyticAt_mgf hInterior
  exact (occupationPrefactor_analytic m).mul (hAt.comp occupationParameter_analytic)

private def compositionBudget (C : ℝ) (m k : ℕ) : ℝ :=
  ∑ α : OrderedFinpartition k,
    (C ^ α.length * radialMoment m α.length) *
      ∏ j, ‖iteratedDeriv (α.partSize j) occupationParameter 0‖

private theorem compositionBudget_nonneg {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) :
    0 ≤ compositionBudget C m k := by
  unfold compositionBudget
  exact Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (pow_nonneg hC _) (radialMoment_nonneg _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private def derivativeBudget (C : ℝ) (m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * ‖iteratedDeriv j (occupationPrefactor m) 0‖ *
      compositionBudget C m (k - j)

private theorem derivativeBudget_nonneg {C : ℝ} (hC : 0 ≤ C) (m k : ℕ) :
    0 ≤ derivativeBudget C m k := by
  unfold derivativeBudget
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      (compositionBudget_nonneg hC _ _)

private theorem norm_iteratedDeriv_occupationMgfExtension_le {m : ℕ} {X : PhaseLabel m → ℝ}
    (hX₀ : ∀ z, 0 ≤ X z) {C : ℝ} (hUpper : ∀ z, X z ≤ C * carrierRadius z)
    (hInterior : 0 ∈ interior (integrableExpSet X (labelGaussian m))) (k : ℕ) :
    ‖iteratedDeriv k (occupationMgfExtension X) 0‖ ≤ derivativeBudget C m k := by
  have hAt : AnalyticAt ℝ (mgf X (labelGaussian m)) (occupationParameter 0) := by
    rw [occupationParameter_zero]
    exact analyticAt_mgf hInterior
  have hComp (i : ℕ) :
      ‖iteratedDeriv i (mgf X (labelGaussian m) ∘ occupationParameter) 0‖ ≤
        compositionBudget C m i := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (n := (i : ℕ∞ω))
      hAt.contDiffAt occupationParameter_analytic.contDiffAt le_rfl, occupationParameter_zero]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    simp only [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right
      (norm_iteratedDeriv_label_mgf_le hX₀ hUpper hInterior α.length)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [occupationMgfExtension,
    iteratedDeriv_mul (occupationPrefactor_analytic m).contDiffAt
      (hAt.comp occupationParameter_analytic).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hComp _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

private theorem left_mgf_moment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : Measurable X) (hX₀ : ∀ z, 0 ≤ X z) {G : ℝ → ℝ} (hG : AnalyticAt ℝ G 0)
    (hEq : Set.EqOn (mgf X μ) G (Set.Ioo (-(1 / 2 : ℝ)) 0)) (k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (X z ^ k) ∂μ) ≤ ENNReal.ofReal ‖iteratedDeriv k G 0‖ := by
  have hExp (u : ℝ) (hu : u < 0) : u ∈ interior (integrableExpSet X μ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_Iio.eventually_mem (show u ∈ Set.Iio 0 from hu)] with v hv
    change Integrable (fun z => Real.exp (v * X z)) μ
    apply (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hX).exp.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hv.le (hX₀ z))
  have hPow₀ : 0 ≤ᵐ[μ] (fun z => X z ^ k) := ae_of_all _ fun z => pow_nonneg (hX₀ z) _
  have hPow : Integrable (fun z => X z ^ k) μ :=
    ⟨(hX.pow_const k).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hPow₀).mpr
      (moments_finite_of_left_analytic μ hX hX₀ hG (by norm_num) hEq k)⟩
  have hU : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    Ioo_mem_nhdsLT (by norm_num)
  let f (u : ℝ) (z : Ω) : ℝ := X z ^ k * Real.exp (u * X z)
  have hLim : Tendsto (fun u => ∫ z, f u z ∂μ) (𝓝[<] (0 : ℝ))
      (𝓝 (∫ z, X z ^ k ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => X z ^ k) ?_ ?_ hPow ?_
    · exact Eventually.of_forall fun _ =>
        ((hX.pow_const k).mul (measurable_const.mul hX).exp).aestronglyMeasurable
    · filter_upwards [hU] with u hu
      refine ae_of_all _ fun z => ?_
      dsimp only [f]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hX₀ z) _) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (pow_nonneg (hX₀ z) _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hu.2.le (hX₀ z)))
    · refine ae_of_all _ fun z => ?_
      have hc : ContinuousAt (fun u => f u z) 0 := by dsimp only [f]; fun_prop
      simpa only [f, zero_mul, Real.exp_zero, mul_one] using hc.continuousWithinAt.tendsto
  have hD : (fun u => ∫ z, f u z ∂μ) =ᶠ[𝓝[<] (0 : ℝ)] iteratedDeriv k G := by
    filter_upwards [hU] with u hu
    have hLoc : mgf X μ =ᶠ[𝓝 u] G := (isOpen_Ioo.eventually_mem hu).mono fun _ hv => hEq hv
    rw [← hLoc.iteratedDeriv_eq k, iteratedDeriv_mgf (hExp u hu.2)]
  have hLimD : Tendsto (iteratedDeriv k G) (𝓝[<] (0 : ℝ)) (𝓝 (iteratedDeriv k G 0)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hG.iterated_deriv k).continuousAt.continuousWithinAt.tendsto
  rw [← ofReal_integral_eq_lintegral_ofReal hPow hPow₀, tendsto_nhds_unique (hLim.congr' hD) hLimD]
  exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)

private theorem occupationMgfExtension_agrees {m n : ℕ} {p : Prior} {S : Tangent}
    {H : Hilbert} {ħ : ℝ} (F : Fock H ħ) (D : Difference p n S)
    (b : OrthonormalBasis (Fin m) ℂ (carrier D))
    (ρ : Density (fockCarrier F (carrier D)))
    (hρ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) :
    Set.EqOn (mgf (fun e : ℝ => max 0 e) (Measure.sum (fun i => F.number.law (ρ.vec i : H.E))))
      (occupationMgfExtension (gaussianQuadratic (finiteCovariance D b))) (Set.Ioo (-(1 / 2 : ℝ)) 0) := by
  intro u hu
  let X := gaussianQuadratic (finiteCovariance D b)
  have hExp₁ : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu.2
  have hExp₀ : (1 / 2 : ℝ) < Real.exp u := by linarith [hu.1, Real.add_one_le_exp u]
  let s := occupationParameter u
  have hs : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hExp₁) (by positivity)
  have hs₁ : -2 * s ≤ 1 := by
    dsimp only [s, occupationParameter]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let t := Real.sqrt (-2 * s)
  have ht : t ^ 2 = -2 * s := Real.sq_sqrt (by linarith)
  have hrate : gaussianWeylRate t = Real.exp u := by
    rw [gaussianWeylRate, ht]
    dsimp only [s, occupationParameter]
    have h₁ : Real.exp u + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hval (z : PhaseLabel m) :
      gaussian p n S (ampLabel D b (t • z)) = t ^ 2 * X z :=
    (finiteCovariance_value D b (ampLabel_valid D b _) _ rfl).trans
      (gaussianQuadratic_scale (finiteCovariance D b) t z)
  have havg := carrierState_average F D b ρ (ht.trans_le hs₁) hρ
  simp_rw [hval, hrate, exp_rpow_eq, ht] at havg
  simp only [show ∀ z : PhaseLabel m, -(-2 * s * X z / 2) = s * X z by intro; ring,
    show 1 + -2 * s / 2 = 1 - s by ring] at havg
  change (∫ z : PhaseLabel m, gaussianWeylWeight z * Real.exp (s * X z)) =
    (Real.pi / (1 - s)) ^ m * ∫ e, Real.exp (u * max 0 e) ∂_ at havg
  change (∫ e, Real.exp (u * max 0 e) ∂_) = ((1 - s) / Real.pi) ^ m * mgf X (labelGaussian m) s
  rw [mgf, labelGaussian_integral, havg]
  have h₁ : 1 - s ≠ 0 := by linarith
  rw [← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm Real.pi (1 - s),
    div_self (mul_ne_zero h₁ Real.pi_ne_zero), one_pow, one_mul]

/-- A common bound on the finite covariance quadratic and a dimension cap
give one finite integer occupation moment budget for all corresponding
normal Gaussian densities, on the original number spectrum. -/
theorem finiteCarrierGaussian_occupation_pow_uniform (C : ℝ) (hC : 0 ≤ C) (cap k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {m n : ℕ} {p : Prior} {S : Tangent} {H : Hilbert} {ħ : ℝ}
      (F : Fock H ħ) (D : Difference p n S)
      (b : OrthonormalBasis (Fin m) ℂ (carrier D)), m ≤ cap →
      (∀ z : PhaseLabel m, z ⬝ᵥ finiteCovariance D b *ᵥ z ≤ C * carrierRadius z) →
      ∀ (ρ : Density (fockCarrier F (carrier D))),
      (∀ f, Amplitude f → ampLp f ∈ carrier D →
        ρ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ)) →
      (∫⁻ e, ENNReal.ofReal (e ^ k) ∂Measure.sum (fun i => F.number.law (ρ.vec i : H.E))) ≤
        ENNReal.ofReal B := by
  let B := ∑ m ∈ Finset.range (cap + 1), derivativeBudget C m k
  refine ⟨B, Finset.sum_nonneg (fun _ _ => derivativeBudget_nonneg hC _ _), ?_⟩
  intro m n p S H ħ F D b hd hCov ρ hρ
  let X := gaussianQuadratic (finiteCovariance D b)
  have hX₀ (z : PhaseLabel m) : 0 ≤ X z := by
    change 0 ≤ z ⬝ᵥ finiteCovariance D b *ᵥ z
    rw [← finiteCovariance_value D b (ampLabel_valid D b z) z rfl]
    unfold gaussian
    positivity
  have hInterior := label_mgf_interior (gaussianQuadratic_continuous _).measurable hX₀ hC hCov
  let σ : State H := ⟨fun i => (ρ.vec i : H.E), ρ.trace_one⟩
  let μ := Witness.stateLaw σ F.number
  have hMoment := left_mgf_moment_le μ (measurable_const.max measurable_id)
    (fun e => le_max_left 0 e) (occupationMgfExtension_analytic hInterior)
    (occupationMgfExtension_agrees F D b ρ hρ) k
  have hEq : (∫⁻ e, ENNReal.ofReal (e ^ k) ∂μ) =
      ∫⁻ e, ENNReal.ofReal ((max 0 e) ^ k) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [stateLaw_number_ae_nat F σ] with e he
    obtain ⟨j, rfl⟩ := he
    rw [max_eq_right (Nat.cast_nonneg j)]
  refine hEq.le.trans (hMoment.trans (ENNReal.ofReal_le_ofReal ?_))
  exact (norm_iteratedDeriv_occupationMgfExtension_le hX₀ hCov hInterior k).trans
    (Finset.single_le_sum (fun j _ => derivativeBudget_nonneg hC j k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

end QG.Scalar.Integration
