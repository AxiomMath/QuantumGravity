import QG.Scalar.Scattering.LateTime.Groups.LateGroupScalar
import QG.Scalar.Scattering.LateTime.Groups.LateGroupMove
import QG.Scalar.Scattering.LateTime.Groups.LateBoxSection

/-! Lift the scalar radial approximation error to the Cartesian Hilbert space. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private spectatorRestVolume from QG.Scalar.Scattering.Radial.RadialSpectator
open private lateCartesianCoordinates lateCartesianCoordinates_quasi
  from QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
open private lateBoxSection_good from QG.Scalar.Scattering.LateTime.Groups.LateBoxSection
open private lateRadialBox_length from QG.Scalar.Scattering.LateTime.Groups.LateRadialBox
open private lintegral_lp_norm_sq from QG.Scalar.Scattering.Radial.OccupationRadialIntertwine

private def lateGroupProduct_point (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (z : ActiveSpectatorRestBase m n) (y : ℝ) : Shell (2+m) :=
  c.hbar⁻¹ • shellAt z.2.2 (massAt ϑ y) (momentumAt ϑ z.2.1 y)

private theorem lateGroupProduct_pull_ae (c : Constants) (ϑ : Cutoff) (m n : ℕ)
    (u : LowerClockCartesianL2 m n) (f : Shell n × Shell (2+m) → ℂ)
    (hu : ⇑u =ᵐ[lowerClock_cartesianMeasure m n] f) :
    lateCartesianPull c ϑ m n u =ᵐ[(activeSpectatorRestMeasure m n).prod (volume : Measure ℝ)]
      fun z => (lateGroupDensity c (lateGroupProduct_point c ϑ z.1 z.2) : ℂ) *
        f (z.1.1, lateGroupProduct_point c ϑ z.1 z.2) := by
  have hgood : ∀ᵐ z ∂spectatorRestVolume m n, total z.1.2.2 = (1, 0) :=
    Measure.quasiMeasurePreserving_fst.ae ((lateBoxSection_good m n).mono fun _ hz => hz.1)
  filter_upwards [lateCartesianPull_ae c ϑ m n u,
    (lateCartesianCoordinates_quasi c ϑ m n).ae hu, hgood] with z hpull hrep htotal
  let p := occupationLogMassShell ϑ (z.1.2, z.2)
  let P := momentumAt ϑ z.1.2.1 z.2
  have hp : c.hbar • (c.hbar⁻¹ • p) = p := smul_inv_smul₀ c.quantum.ne' p
  have hP : total p = P := total_shellAt_momentumAt ϑ z.1.2.2 htotal z.1.2.1 z.2
  change u (z.1.1, c.hbar⁻¹ • p) = f (z.1.1, c.hbar⁻¹ • p) at hrep
  rw [hpull]
  change (halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) *
      ((jac c p : ℂ) * u (z.1.1, c.hbar⁻¹ • p)) =
    (lateGroupDensity c (c.hbar⁻¹ • p) : ℂ) * f (z.1.1, c.hbar⁻¹ • p)
  rw [hrep, lateGroupDensity, hp, hP, invariantMass_momentumAt, Complex.ofReal_mul, mul_assoc]

private theorem lateGroupProduct_rest_norm (ϑ : Cutoff) (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {μ D : ℝ}, μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ R : RadialProductL2 (activeSpectatorRestMeasure m n),
      (∀ᵐ z ∂activeSpectatorRestMeasure m n, ∀ᵐ y ∂(volume : Measure ℝ),
        ‖R (z,y)‖ ≤ D ∧ (R (z,y) ≠ 0 → ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧
          massAt ϑ y ∈ Icc μ 1)) →
      ‖R‖ ≤ C * D / μ := by
  let ν := activeSpectatorRestMeasure m n
  let S : Set (ActiveSpectatorRestBase m n) :=
    Metric.closedBall (0 : Shell n) 1 ×ˢ (Metric.closedBall (0 : Space3) 1 ×ˢ univ)
  have hS : MeasurableSet S := measurableSet_closedBall.prod (measurableSet_closedBall.prod .univ)
  have hSfinite : ν S ≠ ∞ := by
    let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
    let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) := Measure.prod.instSFinite
    dsimp only [ν, S, activeSpectatorRestMeasure]
    rw [Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne
      (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _))
  have hzS (z : ActiveSpectatorRestBase m n) : z ∈ S ↔ ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 := by
    simp [S, Metric.mem_closedBall]
  let K := 3 * ν.real S
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro μ D hμ hD R hR
  let a := Real.log μ - Real.log ϑ.massUnit
  let b := -Real.log ϑ.massUnit
  let I := Icc a b
  have hI : MeasurableSet I := measurableSet_Icc
  have hmass (y : ℝ) (hy : massAt ϑ y ∈ Icc μ 1) : y ∈ I := by
    have hmexp (t : ℝ) : massAt ϑ t = Real.exp (t + Real.log ϑ.massUnit) := by
      rw [massAt, Real.exp_add, Real.exp_log ϑ.massUnit_pos, mul_comm]
    have hlo := hy.1
    have hhi := hy.2
    rw [hmexp, ← Real.exp_log hμ.1, Real.exp_le_exp] at hlo
    rw [hmexp, ← Real.exp_zero, Real.exp_le_exp] at hhi
    refine ⟨sub_le_iff_le_add.mpr hlo, ?_⟩
    dsimp only [b]
    linarith
  have hlen : volume I ≤ ENNReal.ofReal (3 / μ^2) := by
    change volume (Icc a b) ≤ _
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a, b]
    linarith [lateRadialBox_length hμ]
  let A (z : ActiveSpectatorRestBase m n × ℝ) := ENNReal.ofReal (‖R z‖ ^ 2)
  have hA : AEMeasurable A (ν.prod (volume : Measure ℝ)) :=
    (Lp.stronglyMeasurable R).measurable.norm.pow_const 2 |>.ennreal_ofReal.aemeasurable
  have hsection : ∀ᵐ z ∂ν, (∫⁻ y, A (z,y)) ≤
      S.indicator (fun _ => ENNReal.ofReal (D^2) * volume I) z := by
    filter_upwards [hR] with z hz
    by_cases hzmem : z ∈ S
    · rw [indicator_of_mem hzmem]
      calc
        _ ≤ ∫⁻ y, I.indicator (fun _ => ENNReal.ofReal (D^2)) y := by
          apply lintegral_mono_ae
          filter_upwards [hz] with y hy
          by_cases hymem : y ∈ I
          · rw [indicator_of_mem hymem]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hy.1 2)
          · have hr : R (z,y) = 0 := by
              by_contra hn
              exact hymem (hmass y (hy.2 hn).2.2)
            simp [A, hr, hymem]
        _ = _ := by rw [lintegral_indicator hI, lintegral_const, Measure.restrict_apply_univ]
    · rw [indicator_of_notMem hzmem]
      calc
        _ ≤ ∫⁻ _ : ℝ, 0 := by
          apply lintegral_mono_ae
          filter_upwards [hz] with y hy
          have hr : R (z,y) = 0 := by
            by_contra hn
            obtain ⟨h₁,h₂,_⟩ := hy.2 hn
            exact hzmem ((hzS z).mpr ⟨h₁,h₂⟩)
          simp [A, hr]
        _ = _ := lintegral_zero
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD) hμ.1.le)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  calc
    _ = ∫⁻ z, (∫⁻ y : ℝ, A (z,y)) ∂ν := by
      rw [← lintegral_lp_norm_sq R, lintegral_prod A hA]
    _ ≤ ∫⁻ z, S.indicator (fun _ => ENNReal.ofReal (D^2) * volume I) z ∂ν :=
      lintegral_mono_ae hsection
    _ = ENNReal.ofReal (D^2) * volume I * ν S := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (D^2) * ENNReal.ofReal (3 / μ^2) * ν S := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_toReal hSfinite, ← ENNReal.ofReal_mul (sq_nonneg D),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg D) (by positivity))]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt hK]
      dsimp only [K, Measure.real]
      ring

private theorem lateGroupProduct_pull_norm (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ‖(lateCartesianPull c ϑ m n).toContinuousLinearMap‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact ((lateCartesianPull c ϑ m n).norm_map u).le

/-- The scalar Cartesian principal-value operator has a width-uniform norm bound. -/
theorem norm_lateGroupScalar_le (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) :
    ‖lateGroupScalar c ϑ w m n‖ ≤ radialMultiplierBound ϑ := by
  let U := (lateCartesianPull c ϑ m n).toContinuousLinearMap
  let T := fieldRestWidth ϑ (some w) m n
  have hU : ‖U‖ ≤ 1 := lateGroupProduct_pull_norm c ϑ m n
  have hT : ‖T‖ ≤ radialMultiplierBound ϑ :=
    (norm_radialProductOperator_le _).trans (radialFourierOperator_norm_le ϑ w)
  calc
    _ ≤ ‖U.adjoint‖ * ‖T.comp U‖ := opNorm_comp_le _ _
    _ ≤ ‖U‖ * (‖T‖ * ‖U‖) := by
      rw [adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (radialMultiplierBound ϑ * 1) := by
      gcongr
      exact radialMultiplierBound_nonneg ϑ
    _ = _ := by rw [one_mul, mul_one]

/-- Lift an a.e. radial error on the two momentum balls and mass interval to the
Cartesian scalar principal-value operator. -/
theorem late_group_product (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w μ D : ℝ}, WidthValid (some w) → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ (f g : Shell n × Shell (2+m) → ℂ) (u v : LowerClockCartesianL2 m n),
      (⇑u =ᵐ[lowerClock_cartesianMeasure m n] f) →
      (⇑v =ᵐ[lowerClock_cartesianMeasure m n] g) →
      (∀ (z : Shell n) (a : Space3) (q : Shell (2+m)), total q = (1, 0) →
        (∀ i, q i ≠ 0) →
        let p := fun y => c.hbar⁻¹ • shellAt q (massAt ϑ y) (momentumAt ϑ a y)
        ∀ U : RadialScalarL2, ⇑U =ᵐ[volume] (fun y => (lateGroupDensity c (p y) : ℂ) * f (z,p y)) →
        ∀ᵐ y ∂(volume : Measure ℝ),
          let r := radialFourierOperator ϑ w U y - (lateGroupDensity c (p y) : ℂ) * g (z,p y)
          ‖r‖ ≤ D ∧ (r ≠ 0 → ‖z‖ ≤ 1 ∧ ‖a‖ ≤ 1 ∧ massAt ϑ y ∈ Icc μ 1)) →
      ‖lateGroupScalar c ϑ w m n u - v‖ ≤ C * D / μ := by
  obtain ⟨C, hC, hbound⟩ := lateGroupProduct_rest_norm ϑ m n
  refine ⟨C, hC, ?_⟩
  intro w μ D _ hμ hD f g u v hu hv herr
  let ν := activeSpectatorRestMeasure m n
  let U := lateCartesianPull c ϑ m n
  let F : RadialProductL2 ν := U u
  let G : RadialProductL2 ν := U v
  let T := radialFourierOperator ϑ w
  let A := radialProductOperator ν T F
  let R := A - G
  have hR : ‖R‖ ≤ C * D / μ := by
    apply hbound hμ hD R
    have hfrep := Measure.ae_ae_eq_curry_of_prod (lateGroupProduct_pull_ae c ϑ m n u f hu)
    have hgrep := Measure.ae_ae_eq_curry_of_prod (lateGroupProduct_pull_ae c ϑ m n v g hv)
    filter_upwards [lateBoxSection_good m n, ae_radialProductOperator_section T F,
      ae_radialSection_coe (Lp.memLp F), hfrep, hgrep,
      Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_sub A G), ae_radialSection_coe (Lp.memLp A)]
      with z hz hT hF hfr hgr hsub hA
    have hE := herr z.1 z.2.1 z.2.2 hz.1 hz.2 (radialSection F z) (hF.trans hfr)
    filter_upwards [hE, hgr, hsub, hA] with y he hg hd ha
    let p := lateGroupProduct_point c ϑ z y
    have hr : R (z,y) =
        T (radialSection F z) y - (lateGroupDensity c p : ℂ) * g (z.1,p) := by
      change (A - G) (z,y) = _
      have hd' : (A - G) (z,y) = A (z,y) - G (z,y) := hd
      have hg' : G (z,y) = (lateGroupDensity c p : ℂ) * g (z.1,p) := hg
      have hT' : radialSection A z = T (radialSection F z) := hT
      rw [hd', ← ha, hT', hg']
    rw [hr]
    exact he
  let L := U.toContinuousLinearMap
  have hLv : L.adjoint (L v) = v :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self U) v
  have hL : ‖L.adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact lateGroupProduct_pull_norm c ϑ m n
  let A' := fieldRestWidth ϑ (some w) m n (L u)
  let R' := A' - L v
  calc
    _ = ‖L.adjoint R'‖ := by
      change ‖L.adjoint A' - v‖ = ‖L.adjoint (A' - L v)‖
      rw [map_sub, hLv]
    _ ≤ ‖R'‖ := (L.adjoint.le_of_opNorm_le hL R').trans_eq (one_mul _)
    _ ≤ _ := hR

end QG.Scalar.Scattering
