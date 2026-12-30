import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredPair
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustedAngularLimit
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

/-! Continuity and normalized rest narrowing of the measured mixed kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel
open BoundedFibreKernel (columnPair)

open private continuous_mixedAngularSpin continuousAt_mixedAngularSpin mixedAngularSpin_locally_bounded
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLimit
open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit
open private unweightedCrossing_measurable unweightedCrossing_bound
  from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

private theorem measurable_mixedChartSpin_entries (u : Angular) (hu : Continuous u) (P : futureCone) :
    Measurable (fun a : AngularIndex => mixedChartSpin u P a.1 a.2) :=
  measurable_from_prod_countable_left fun i => (continuous_mixedAngularSpin hu P.property i).measurable

private theorem memLp_mixedChartSpin (u : Angular) (hu : Continuous u) (P : futureCone) :
    MemLp (fun a : AngularIndex => mixedChartSpin u P a.1 a.2) 2 angularPhase := by
  obtain ⟨C,_,hC⟩ := mixedAngularSpin_locally_bounded hu P.property
  exact (memLp_const C).mono' (measurable_mixedChartSpin_entries u hu P).aestronglyMeasurable
    (ae_of_all _ fun a => hC.self_of_nhds a.1 a.2)

/-- The boosted angular test as a vector on the fixed angular phase space. -/
def mixedChartSpinLp (u : Angular) (hu : Continuous u) (P : futureCone) : AngularL2 :=
  (memLp_mixedChartSpin u hu P).toLp (fun a => mixedChartSpin u P a.1 a.2)

theorem mixedChartSpinLp_ae (u : Angular) (hu : Continuous u) (P : futureCone) :
    ⇑(mixedChartSpinLp u hu P) =ᵐ[angularPhase] fun a => mixedChartSpin u P a.1 a.2 :=
  MemLp.coeFn_toLp _

theorem continuous_mixedChartSpinLp (u : Angular) (hu : Continuous u) :
    Continuous (mixedChartSpinLp u hu) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  let f (Q : futureCone) (a : AngularIndex) := mixedChartSpin u Q a.1 a.2
  let K := mixedChartSpinLp u hu
  obtain ⟨C,_,hC⟩ := mixedAngularSpin_locally_bounded hu P.property
  have hBound : ∀ᶠ Q : futureCone in 𝓝 P, ∀ a, ‖f Q a‖ ≤ C :=
    (continuous_subtype_val.continuousAt.eventually hC).mono fun _ h a => h a.1 a.2
  have hd (Q : futureCone) : ‖K Q - K P‖ ^ 2 = ∫ a, ‖f Q a - f P a‖ ^ 2 ∂angularPhase := by
    rw [norm_sq_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (K Q) (K P), mixedChartSpinLp_ae u hu Q,
      mixedChartSpinLp_ae u hu P] with a h hQ hP
    rw [h,Pi.sub_apply,hQ,hP]
  have hsq : Tendsto (fun Q => ‖K Q - K P‖ ^ 2) (𝓝 P) (𝓝 0) := by
    simp_rw [hd]
    rw [← integral_zero (μ := angularPhase) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2)
    · exact Eventually.of_forall fun Q =>
        (((measurable_mixedChartSpin_entries u hu Q).sub
          (measurable_mixedChartSpin_entries u hu P)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [hBound] with Q hQ
      exact ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hQ a) (hBound.self_of_nhds a))) 2
    · exact integrable_const _
    · exact ae_of_all _ fun a => by
        have hf : ContinuousAt (fun Q => f Q a) P :=
          (continuousAt_mixedAngularSpin hu P.property a.1 a.2).comp continuous_subtype_val.continuousAt
        simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
          (hf.tendsto.sub (tendsto_const_nhds (x := f P a))).norm.pow 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

section
variable (A : CollisionData) (c : Constants) (α : Adjustment)
    (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))

/-- The measured pairing of two boosted angular tests, extended by zero off the future cone. -/
def fixedTotalMeasuredAngularPair (u v : Angular) (P : Four) : ℂ := by
  classical
  exact if hP : P ∈ futureCone then
    angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) ⟨P,hP⟩ (G ⟨P,hP⟩))
      (mixedChartSpin u P) (mixedChartSpin v P)
  else 0

theorem fixedTotalMeasuredAngularPair_of_mem (u v : Angular) (P : futureCone) :
    fixedTotalMeasuredAngularPair A c α G u v P =
      angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P (G P))
        (mixedChartSpin u P) (mixedChartSpin v P) := by
  simp only [fixedTotalMeasuredAngularPair, dite_eq_left P.property]

theorem angularPair_fixedTotalMeasuredKernel_mixedChartSpin {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (P : futureCone) :
    angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P (G P))
      (mixedChartSpin u P) (mixedChartSpin v P) =
      angularPair (angularSeries (boostedOrderedSG c (adjusted A α) true P))
        (mixedChartSpin u P) (mixedChartSpin v P) -
        ∫ s, ⟪columnPair angularPhase
          (fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) P (s.2-1))
          (mixedChartSpinLp v hv P), fixedTotalCrossingMiddle P P.property (G P) s
            (columnPair angularPhase
              (fixedTotalDressedPhysicalMixedColumn A c α.β ((α.smooth 0).continuousOn) P s.1)
              (mixedChartSpinLp u hu P))⟫_ℂ ∂mixedDuhamelMeasure := by
  rw [angularPair_fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P (G P)
    (mixedChartSpin u P) (mixedChartSpin v P) (mixedChartSpinLp u hu P) (mixedChartSpinLp v hv P)
    (mixedChartSpinLp_ae u hu P) (mixedChartSpinLp_ae v hv P),
    trialMixedRestAngularKernel_adjusted A c α P]

private theorem fixedTotalMeasuredAngularPair_eq_lp {u v : Angular}
    (hu : Continuous u) (hv : Continuous v) (P : futureCone) :
    fixedTotalMeasuredAngularPair A c α G u v P =
      angularPair (angularSeries (boostedOrderedSG c (adjusted A α) true P))
        (mixedChartSpin u P) (mixedChartSpin v P) +
      angularL2TestPairing (mixedChartSpinLp u hu P) (mixedChartSpinLp v hv P)
        (fixedTotalUnweightedMixedDuhamel A c α.β ((α.smooth 0).continuousOn) P (G P)) := by
  rw [fixedTotalMeasuredAngularPair_of_mem, angularPair_fixedTotalMeasuredKernel_mixedChartSpin A c α G hu hv P,
    angularL2TestPairing_fixedTotalUnweightedMixedDuhamel, sub_eq_add_neg]

variable (hG : ∀ (s : ℝ) (w : (fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future).E),
    Continuous (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U s w))
    (hColumn : Continuous (fixedTotalPhysicalMixedColumnLp A c))

include hG hColumn

set_option maxHeartbeats 900000 in
theorem continuous_fixedTotalMeasuredAngularPair {u v : Angular}
    (hu : AngularTest u) (hv : AngularTest v) :
    Continuous (fun P : futureCone => fixedTotalMeasuredAngularPair A c α G u v P) := by
  have hDiag : Continuous (fun P : futureCone =>
      angularPair (angularSeries (boostedOrderedSG c (adjusted A α) true P))
        (mixedChartSpin u P) (mixedChartSpin v P)) := by
    apply continuous_iff_continuousAt.mpr
    intro P
    exact (continuousAt_adjustedMixedAngularPair c (adjusted A α) P.property hu hv).comp
      continuous_subtype_val.continuousAt
  have hDuhamel : Continuous (fun P : futureCone =>
      fixedTotalUnweightedMixedDuhamel A c α.β ((α.smooth 0).continuousOn) P (G P)) := by
    apply continuous_iff_continuousAt.mpr
    intro P
    exact continuousAt_fixedTotalPhysicalMixedDuhamel A c α.β ((α.smooth 0).continuousOn) P G
      (fun s w => (hG s w).continuousAt) hColumn.continuousAt
      unweightedCrossing_measurable zero_le_one unweightedCrossing_bound
  have hCross := continuous_angularL2TestPairing.comp
    (hDuhamel.prodMk ((continuous_mixedChartSpinLp u hu.1).prodMk (continuous_mixedChartSpinLp v hv.1)))
  exact (hDiag.add hCross).congr fun P => (fixedTotalMeasuredAngularPair_eq_lp A c α G hu.1 hv.1 P).symm

theorem continuousAt_fixedTotalMeasuredAngularPair {u v : Angular}
    (hu : AngularTest u) (hv : AngularTest v) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fixedTotalMeasuredAngularPair A c α G u v) P := by
  have hc : ContinuousOn (fixedTotalMeasuredAngularPair A c α G u v) futureCone :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_fixedTotalMeasuredAngularPair A c α G hG hColumn hu hv)
  exact hc.continuousAt (isOpen_futureCone.mem_nhds hP)

theorem tendsto_fixedTotalMeasuredAngularPair_average {t : ℝ} (ht : 0 < t) {u v : Angular}
    (hu : AngularTest u) (hv : AngularTest v) :
    let m := c.mass * Real.sqrt t
    let P₀ := physicalRestCentre c ⟨t,ht⟩
    Tendsto (fun δ => ∫ P in futureCone,
      ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) • fixedTotalMeasuredAngularPair A c α G u v P)
      (𝓝[>] (0 : ℝ))
      (𝓝 (angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P₀ (G P₀)) u v)) := by
  intro m P₀
  have hm : 0 < m := mul_pos (Real.sqrt_pos.2 (div_pos c.quantum c.gravity)) (Real.sqrt_pos.2 ht)
  have hP : (m, (0 : Space3)) ∈ futureCone := by simpa [futureCone] using hm
  let f := fixedTotalMeasuredAngularPair A c α G u v
  have hc (P : Four) (hP' : P ∈ futureCone) : ContinuousAt f P :=
    continuousAt_fixedTotalMeasuredAngularPair A c α G hG hColumn hu hv hP'
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_futureCone.mem_nhds hP)
  have hsub : Metric.closedBall (m, 0) (R / 2) ⊆ futureCone :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hcball : ContinuousOn f (Metric.closedBall (m, 0) (R / 2)) :=
    fun P hP' => (hc P (hsub hP')).continuousWithinAt
  have hi : IntegrableOn f (Metric.ball (m, 0) (R / 2)) volume :=
    (hcball.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have h := tendsto_restWeight_average hm (hc (m, 0) hP) (half_pos hR) hi
  have hu' : mixedChartSpin u (m, 0) = u := funext fun a => funext (mixedChartSpin_at_rest hm hu a)
  have hv' : mixedChartSpin v (m, 0) = v := funext fun a => funext (mixedChartSpin_at_rest hm hv a)
  have hAtRest : f (m, 0) =
      angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P₀ (G P₀)) u v := by
    change fixedTotalMeasuredAngularPair A c α G u v P₀ = _
    rw [fixedTotalMeasuredAngularPair_of_mem]
    change angularPair (fixedTotalMeasuredKernel A c α.β ((α.smooth 0).continuousOn) P₀ (G P₀))
      (mixedChartSpin u (m, 0)) (mixedChartSpin v (m, 0)) = _
    rw [hu',hv']
  simpa only [hAtRest] using h

end

end QG.Scalar.Scattering
