import QG.Scalar.Fields.Newton.Spin.NewtonTaylorCoordinates
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorPosition

/-! Centered Taylor coordinates for boundedly supported amplitudes. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry
open private integral_column_pair from QG.Scalar.Fields.Newton.Spin.NewtonTaylorCoordinates
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false

local notation "θ₁" => (fun _ : Space3 => (1 : ℝ))

private theorem oneMultiplier_mem_Icc (k : Space3) : θ₁ k ∈ Icc 0 1 :=
  ⟨zero_le_one, le_rfl⟩

private theorem amplitude_phase_smul_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Amp} (hf : Amplitude f)
    {R : ℝ} (hfs : ∀ k, f k ≠ 0 → ‖k‖ ≤ R) (b : Space3) (d : Component)
    {v : Space3 → E} (hv : Continuous v) :
    Integrable (fun k => (f k d * cis ⟪b,k⟫_ℝ) • v k) := by
  let B := closedBall (0 : Space3) R
  let μ := (volume : Measure Space3).restrict B
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : Space3) R).measure_lt_top⟩
  have hf₁ : Integrable (fun k => f k d) μ :=
    ((hf.1 d).restrict B).integrable (by norm_num)
  have hPhase : Continuous (fun k : Space3 => cis ⟪b,k⟫_ℝ) := by unfold cis; fun_prop
  have hfPhase : Integrable (fun k => f k d * cis ⟪b,k⟫_ℝ) μ :=
    hf₁.mul_bdd hPhase.aestronglyMeasurable (Eventually.of_forall fun _ => (norm_cis_delay _).le)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hv.continuousOn
  have hOn : IntegrableOn (fun k => (f k d * cis ⟪b,k⟫_ℝ) • v k) B :=
    hfPhase.smul_bdd C hv.aestronglyMeasurable ((ae_restrict_mem measurableSet_closedBall).mono hC)
  refine hOn.integrable_of_forall_notMem_eq_zero fun k hk => ?_
  have hfk : f k = 0 := by
    by_contra hne
    exact hk (by simpa [B, mem_closedBall, dist_zero_right] using hfs k hne)
  simp [hfk]

variable {g θ' : Space3 → ℝ} (hg : Measurable g) (hθ'm : Measurable θ')
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- The phased incoming amplitude is integrable against each Taylor column
on a bounded momentum support. -/
theorem orbit_calibration_column_integrable (hgi : Integrable g) (c : Constants) (b : Space3)
    {f : Amp} (hf : Amplitude f) {R : ℝ} (hfs : ∀ k, f k ≠ 0 → ‖k‖ ≤ R) (d : Component) :
    Integrable (fun k : Space3 => (f k d * cis ⟪b,k⟫_ℝ) •
      trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c d k) :=
  amplitude_phase_smul_integrable hf hfs b d
    (trialTaylorColumn_continuous hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS
      hgi continuous_const c d)

/-- The integrated Taylor columns are the order-zero coordinates of the
centered localized energy wave with constant-one input multiplier. -/
theorem orbit_calibration_coordinates (hgi : Integrable g) (c : Constants) (b : Space3)
    {f : Amp} (hf : Amplitude f) {R : ℝ} (hfs : ∀ k, f k ≠ 0 → ‖k‖ ≤ R)
    (hX : X 2 (trialLocalizedWave g θ₁ θ' b (toEnergy c f))) :
    (∑ d, ∫ k : Space3, (f k d * cis ⟪b,k⟫_ℝ) •
      trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c d k) =
      coordinates 0 (DS.translate (-b) (trialLocalizedWave g θ₁ θ' b (toEnergy c f))) := by
  classical
  let μ : Measure Space3 := volume
  let F (d : Component) (k : Space3) : TrialColumnSpace :=
    (f k d * cis ⟪b,k⟫_ℝ) •
      trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c d k
  have hF (d : Component) : Integrable (F d) μ :=
    orbit_calibration_column_integrable hg hθ'm hθ' hS hgi c b hf hfs d
  let y := DS.translate (-b) (trialLocalizedWave g θ₁ θ' b (toEnergy c f))
  have hy : X 0 y := (lower_X (by decide : (0 : ℕ) ≤ 2) (X_translate hX (-b))).1
  change (∑ d, ∫ k, F d k ∂μ) = coordinates 0 y
  funext a
  rw [Finset.sum_apply]
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component => Lp ℂ 2 μ) a
  have hProject (d : Component) :
      (∫ k, F d k ∂μ) a = ∫ k, F d k a ∂μ := by
    exact (P.integral_comp_comm (hF d)).symm
  simp_rw [hProject]
  apply ext_inner_left ℂ
  intro u
  let w (d : Component) (k : Space3) := f k d * cis ⟪b,k⟫_ℝ *
    (Real.sqrt (c.hbar * ‖k‖) : ℂ)
  have hw (d : Component) : Integrable (w d) μ := by
    have hEnergy : Continuous (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_norm))
    simpa only [w, smul_eq_mul] using amplitude_phase_smul_integrable hf hfs b d hEnergy
  let K (d : Component) (k p : Space3) := w d k * trialLocalizedColumn g θ₁ θ' a d p k
  have hRep (d : Component) (k : Space3) : ⇑(F d k a) =ᵐ[μ] K d k := by
    let L := trialLocalizedLpColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS a d k
    let s := w d k
    change ⇑((f k d * cis ⟪b,k⟫_ℝ) • ((Real.sqrt (c.hbar * ‖k‖) : ℂ) • L)) =ᵐ[μ] _
    rw [smul_smul]
    filter_upwards [Lp.coeFn_smul s L,
      trialLocalizedLpColumn_ae_eq hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS a d k]
      with p hp hL
    exact hp.trans (congrArg (s * ·) hL)
  let D := tsupport θ'
  have hD : MeasurableSet D := isClosed_closure.measurableSet
  let : IsFiniteMeasure (μ.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hu : Integrable (D.indicator (fun p => ‖u p‖)) μ :=
    (integrable_indicator_iff hD).mpr
      (MemLp.integrable (by norm_num) ((Lp.memLp u).norm.restrict D))
  let M := 6 * trialFourierScale ^ 2 * (∫ x, ‖g x‖)
  let Q (d : Component) (z : Space3 × Space3) := conj (u z.2) * K d z.1 z.2
  have hQ (d : Component) : Integrable (Q d) (μ.prod μ) := by
    have hK : AEStronglyMeasurable (Function.uncurry (K d)) (μ.prod μ) :=
      ((hw d).aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
        ((trialLocalizedColumn_measurable hg measurable_const hθ'm a d).comp
          measurable_swap).aestronglyMeasurable
    have hQu : AEStronglyMeasurable (Q d) (μ.prod μ) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving quasiMeasurePreserving_snd)).mul hK
    refine (((hw d).norm.mul_const M).mul_prod hu).mono' hQu (Eventually.of_forall fun z => ?_)
    by_cases hz : z.2 ∈ D
    · simp only [Q, K, norm_mul, Complex.norm_conj, Set.indicator_of_mem hz]
      rw [mul_comm ‖u z.2‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (trialLocalizedColumn_norm_le g oneMultiplier_mem_Icc hθ' d a z.2 z.1) (norm_nonneg _))
        (norm_nonneg _)
    · have hθz : θ' z.2 = 0 := notMem_tsupport_iff_eventuallyEq.mp hz |>.eq_of_nhds
      simp [Q, K, trialLocalizedColumn_output_support g θ₁ θ' a d hθz, Set.indicator_of_notMem hz]
  have hPair (d : Component) :
      ⟪u, ∫ k, F d k a ∂μ⟫_ℂ = ∫ p, ∫ k, Q d (k,p) ∂μ ∂μ :=
    integral_column_pair u (fun k => F d k a) (P.integrable_comp (hF d)) (K d) (hRep d) (hQ d)
  have hyRep : ⇑(coordinates 0 y a) =ᵐ[μ] fun p => y p a := by
    rw [coordinates, dite_eq_left (hy.1 a)]
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hy.1 a).coeFn_toLp
  have hySum (p : Space3) : y p a = ∑ d, ∫ k, K d k p ∂μ := by
    calc
      _ = ∑ d, ∫ k, trialLocalizedColumn g θ₁ θ' a d p k *
          (cis ⟪b,k⟫_ℝ * toEnergy c f k d) ∂μ := by
        simpa only [y, DS.translate, inner_neg_right, neg_neg, real_inner_comm p b,
          Pi.smul_apply, smul_eq_mul] using trialLocalizedWave_center g θ₁ θ' b p (toEnergy c f) a
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by
          simp only [K, w, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul]
          ring
  rw [inner_sum, L2.inner_def]
  simp_rw [hPair]
  rw [← integral_finsetSum _ (fun d _ => (hQ d).integral_prod_right)]
  apply integral_congr_ae
  filter_upwards [hyRep] with p hp
  simp only [RCLike.inner_apply', hp, hySum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => integral_const_mul (conj (u p)) (fun k => K d k p)

end QG.Scalar.Dynamics.Einstein
