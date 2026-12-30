import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorCoefficient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave
import QG.Scalar.Geometry.Dirichlet.PositionOrbit
import QG.Scalar.Geometry.Normalization.Vacuum

/-! Integrated Taylor columns in the centered physical coordinates. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

private theorem integral_column_pair (u : Lp ℂ 2 (volume : Measure Space3))
    (v : Space3 → Lp ℂ 2 (volume : Measure Space3)) (hv : Integrable v)
    (K : Space3 → Space3 → ℂ) (hK : ∀ k, ⇑(v k) =ᵐ[volume] K k)
    (hQ : Integrable (fun z : Space3 × Space3 => conj (u z.2) * K z.1 z.2)
      ((volume : Measure Space3).prod volume)) :
    ⟪u, ∫ k, v k⟫_ℂ = ∫ p, ∫ k, conj (u p) * K k p := by
  let T := (innerSL ℂ u).restrictScalars ℝ
  calc
    _ = ∫ k, T (v k) := (T.integral_comp_comm hv).symm
    _ = ∫ k, ∫ p, conj (u p) * K k p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun k => by
        change ⟪u, v k⟫_ℂ = _
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hK k] with p hp
        rw [RCLike.inner_apply', hp]
    _ = _ := integral_integral_swap hQ

/-- Integrating the incoming energy columns gives the order-zero coordinates
of the localized energy wave translated to the origin. -/
theorem newton_taylor_coordinates (hgi : Integrable g) (hθc : Continuous θ)
    (c : Constants) (b : Space3) {f : Amp} (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d))
    (hX : X 2 (trialLocalizedWave g θ θ' b (toEnergy c f))) :
    (∑ d, ∫ k : Space3,
      (f k d * cis ⟪b,k⟫_ℝ) • trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k) =
      coordinates 0 (DS.translate (-b) (trialLocalizedWave g θ θ' b (toEnergy c f))) := by
  classical
  let μ : Measure Space3 := volume
  let F (d : Component) (k : Space3) : TrialColumnSpace :=
    (f k d * cis ⟪b,k⟫_ℝ) • trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k
  have hPhase : Continuous (fun k : Space3 => cis ⟪b,k⟫_ℝ) := by unfold cis; fun_prop
  have hF (d : Component) : Integrable (F d) μ :=
    (((hfc d).mul hPhase).smul
      (trialTaylorColumn_continuous hg hθm hθ'm hθ hθ' hS hgi hθc c d)).integrable_of_hasCompactSupport
        (((hfs d).mul_right (f' := fun k => cis ⟪b,k⟫_ℝ)).smul_right
          (f' := trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d))
  let y := DS.translate (-b) (trialLocalizedWave g θ θ' b (toEnergy c f))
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
  have hw (d : Component) : Continuous (w d) :=
    ((hfc d).mul hPhase).mul
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)))
  have hwS (d : Component) : HasCompactSupport (w d) := (hfs d).mul_right.mul_right
  let K (d : Component) (k p : Space3) := w d k * trialLocalizedColumn g θ θ' a d p k
  have hRep (d : Component) (k : Space3) : ⇑(F d k a) =ᵐ[μ] K d k := by
    let L := trialLocalizedLpColumn hg hθm hθ'm hθ hθ' hS a d k
    let s := w d k
    change ⇑((f k d * cis ⟪b,k⟫_ℝ) • ((Real.sqrt (c.hbar * ‖k‖) : ℂ) • L)) =ᵐ[μ] _
    rw [smul_smul]
    filter_upwards [Lp.coeFn_smul s L, trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d k]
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
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  let Q (d : Component) (z : Space3 × Space3) := conj (u z.2) * K d z.1 z.2
  have hQ (d : Component) : Integrable (Q d) (μ.prod μ) := by
    have hK : Measurable (Function.uncurry (K d)) :=
      ((hw d).measurable.comp measurable_fst).mul
        ((trialLocalizedColumn_measurable hg hθm hθ'm a d).comp measurable_swap)
    have hQu : AEStronglyMeasurable (Q d) (μ.prod μ) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving quasiMeasurePreserving_snd)).mul
        hK.aestronglyMeasurable
    refine ((((hw d).integrable_of_hasCompactSupport (hwS d)).norm.mul_const M).mul_prod hu).mono'
      hQu (Eventually.of_forall fun z => ?_)
    by_cases hz : z.2 ∈ D
    · simp only [Q, K, norm_mul, Complex.norm_conj, Set.indicator_of_mem hz]
      rw [mul_comm ‖u z.2‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (trialLocalizedColumn_norm_le g hθ hθ' d a z.2 z.1) (norm_nonneg _))
        (norm_nonneg _)
    · have hθz : θ' z.2 = 0 := notMem_tsupport_iff_eventuallyEq.mp hz |>.eq_of_nhds
      simp [Q, K, trialLocalizedColumn_output_support g θ θ' a d hθz, Set.indicator_of_notMem hz]
  have hPair (d : Component) :
      ⟪u, ∫ k, F d k a ∂μ⟫_ℂ = ∫ p, ∫ k, Q d (k,p) ∂μ ∂μ :=
    integral_column_pair u (fun k => F d k a) (P.integrable_comp (hF d)) (K d) (hRep d) (hQ d)
  have hyRep : ⇑(coordinates 0 y a) =ᵐ[μ] fun p => y p a := by
    rw [coordinates, dite_eq_left (hy.1 a)]
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hy.1 a).coeFn_toLp
  have hySum (p : Space3) : y p a = ∑ d, ∫ k, K d k p ∂μ := by
    calc
      _ = ∑ d, ∫ k, trialLocalizedColumn g θ θ' a d p k *
          (cis ⟪b,k⟫_ℝ * toEnergy c f k d) ∂μ := by
        simpa only [y, DS.translate, inner_neg_right, neg_neg, real_inner_comm p b,
          Pi.smul_apply, smul_eq_mul] using trialLocalizedWave_center g θ θ' b p (toEnergy c f) a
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

end QG.Scalar.Fields
