import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLaunch
import QG.Canonical.RecoverMetric

/-! The radial full cone symbol and its canonical Hamilton equations. -/

noncomputable section
open WithLp Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false

/-- Prior to differentiating, both terms of the Cartesian ADM symbol are retained. -/
def pilotRadialCone (v V : ℝ → ℝ → ℝ) (t : ℝ) (y p : Space3) : ℝ :=
  v t ‖y‖ * ‖p‖ - V t ‖y‖ * ⟪grazingUnitRadius y, p⟫_ℝ

private theorem norm_hasFDerivAt {x : Space3} (hx : x ≠ 0) :
    HasFDerivAt (fun v : Space3 => ‖v‖) (innerSL ℝ (grazingUnitRadius x)) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (Real.hasDerivAt_sqrt (show 0 < ‖x‖ ^ 2 by positivity).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have hfun : (fun z : ℝ => Real.sqrt z) ∘ (fun z : Space3 => ‖z‖ ^ 2) =
      fun z : Space3 => ‖z‖ := funext fun z => Real.sqrt_sq (norm_nonneg z)
  rw [hfun] at h
  apply h.congr_fderiv
  ext1 v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, grazingUnitRadius, real_inner_smul_left]
  field_simp
  try simp

private theorem norm_hasDerivAt {y : ℝ → Space3} {y' : Space3} {t : ℝ} (hy : y t ≠ 0)
    (h : HasDerivAt y y' t) :
    HasDerivAt (fun t => ‖y t‖) ⟪grazingUnitRadius (y t), y'⟫_ℝ t := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply] using
      ((norm_hasFDerivAt hy).comp t h.hasFDerivAt).hasDerivAt

private theorem inner_axis (x : Space3) (i : Axis) : ⟪x, axis i⟫_ℝ = x i := by
  rw [grazingInner_coords]
  simp [axis]

private theorem cone_p_partial {v V : ℝ → ℝ → ℝ} {t : ℝ} {y p : Space3} (hp : p ≠ 0) :
    HasFDerivAt (pilotRadialCone v V t y)
      (v t ‖y‖ • innerSL ℝ (grazingUnitRadius p) -
        V t ‖y‖ • innerSL ℝ (grazingUnitRadius y)) p := by
  have h : HasFDerivAt (fun q : Space3 => ⟪grazingUnitRadius y, q⟫_ℝ)
      (innerSL ℝ (grazingUnitRadius y)) p := (innerSL ℝ _).hasFDerivAt
  exact ((norm_hasFDerivAt hp).const_mul (v t ‖y‖)).sub (h.const_mul (V t ‖y‖))

private theorem cone_y_partial {v V : ℝ → ℝ → ℝ} {t : ℝ} {y p : Space3}
    (hy : y ≠ 0) (hv : DifferentiableAt ℝ (v t) ‖y‖) (hV : DifferentiableAt ℝ (V t) ‖y‖) :
    HasFDerivAt (fun z => pilotRadialCone v V t z p)
      (((deriv (v t) ‖y‖ * ‖p‖ - deriv (V t) ‖y‖ * ⟪grazingUnitRadius y, p⟫_ℝ) +
        (V t ‖y‖ / ‖y‖) * ⟪grazingUnitRadius y, p⟫_ℝ) • innerSL ℝ (grazingUnitRadius y) -
        (V t ‖y‖ / ‖y‖) • innerSL ℝ p) y := by
  have hr := norm_ne_zero_iff.mpr hy
  have hnorm := norm_hasFDerivAt hy
  have hinner : HasFDerivAt (fun z : Space3 => ⟪z, p⟫_ℝ) (innerSL ℝ p) y := by
    have h : HasFDerivAt (fun z : Space3 => ⟪p, z⟫_ℝ) (innerSL ℝ p) y :=
      (innerSL ℝ p).hasFDerivAt
    simpa only [real_inner_comm p] using h
  have hAngle := ((hasDerivAt_inv hr).comp_hasFDerivAt y hnorm).mul hinner
  have h := ((hv.hasDerivAt.comp_hasFDerivAt y hnorm).mul_const ‖p‖).sub
    ((hV.hasDerivAt.comp_hasFDerivAt y hnorm).mul hAngle)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp only [pilotRadialCone, grazingUnitRadius, real_inner_smul_left, Pi.sub_apply,
      Pi.mul_apply, Function.comp_apply]
  · ext1 z
    simp [innerSL_apply_apply, grazingUnitRadius, real_inner_smul_left, div_eq_mul_inv]
    field_simp
    ring

/-- The two components in the defining Hamilton equations of the canonical ray. -/
def pilotConeVector (g : Metric4) (t : ℝ) (y p : Space3) : Space3 × Space3 :=
  (toLp 2 fun i => fderiv ℝ (ScalarModel.Stations.coneFrequency g t y) p (axis i),
    toLp 2 fun i => -fderiv ℝ (fun q => ScalarModel.Stations.coneFrequency g t q p) y (axis i))

/-- The exact vector field of the full symbol, on a positive open annulus. -/
theorem pilotGrazing_cone_vector
    {g : Metric4} {v V : ℝ → ℝ → ℝ} {lo hi t : ℝ} {y p : Space3}
    (symbol : ∀ z : Space3, ‖z‖ ∈ Ioo lo hi →
      ∀ q, ScalarModel.Stations.coneFrequency g t z q = pilotRadialCone v V t z q)
    (hy : y ≠ 0) (hp : p ≠ 0) (hz : ‖y‖ ∈ Ioo lo hi)
    (hv : DifferentiableAt ℝ (v t) ‖y‖) (hV : DifferentiableAt ℝ (V t) ‖y‖) :
    let r := ‖y‖
    let n := grazingUnitRadius y
    let l := ⟪n,p⟫_ℝ
    pilotConeVector g t y p =
      ((v t r / ‖p‖) • p - V t r • n,
        (-(deriv (v t) r * ‖p‖) + deriv (V t) r * l - (V t r / r) * l) • n +
          (V t r / r) • p) := by
  have hpE := (cone_p_partial (v := v) (V := V) (t := t) (y := y) hp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (symbol y hz))
  have hyE := (cone_y_partial hy hv hV).congr_of_eventuallyEq (show
      (fun z => ScalarModel.Stations.coneFrequency g t z p) =ᶠ[𝓝 y]
        (fun z => pilotRadialCone v V t z p) from by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hz.1 hz.2)]
      with z hz'
    exact symbol z hz' p)
  dsimp only [pilotConeVector]
  rw [hpE.fderiv, hyE.fderiv]
  congr 1
  · ext i
    simp [inner_axis, grazingUnitRadius, div_eq_mul_inv, mul_assoc]
  · ext i
    simp only [grazingUnitRadius, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sub_apply, smul_apply, innerSL_apply_apply, inner_axis]
    ring

/-- The canonical ray differentiates the full cone symbol. Its spatial velocity
and covector velocity agree with the radial Hamilton equations in the open annulus. -/
theorem pilotGrazing_ray_equations
    {g : Metric4} {v V : ℝ → ℝ → ℝ} {T lo hi : ℝ} {y p : ℝ → Space3}
    (ray : ScalarModel.Stations.ray g 0 T y p)
    (symbol : ∀ t ∈ Icc 0 T, ∀ z : Space3, ‖z‖ ∈ Ioo lo hi →
      ∀ q, ScalarModel.Stations.coneFrequency g t z q = pilotRadialCone v V t z q)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hy : y t ≠ 0) (hz : ‖y t‖ ∈ Ioo lo hi)
    (hv : DifferentiableAt ℝ (v t) ‖y t‖) (hV : DifferentiableAt ℝ (V t) ‖y t‖) :
    let r := ‖y t‖
    let n := grazingUnitRadius (y t)
    let l := ⟪n, p t⟫_ℝ
    HasDerivAt y ((v t r / ‖p t‖) • p t - V t r • n) t ∧
    HasDerivAt p ((-(deriv (v t) r * ‖p t‖) + deriv (V t) r * l -
        (V t r / r) * l) • n + (V t r / r) • p t) t := by
  obtain ⟨hp, hdy, hdp⟩ := ray t ht
  have h := pilotGrazing_cone_vector (symbol t ht) hy hp hz hv hV
  change HasDerivAt y (pilotConeVector g t (y t) (p t)).1 t at hdy
  change HasDerivAt p (pilotConeVector g t (y t) (p t)).2 t at hdp
  rw [h] at hdy hdp
  exact ⟨hdy, hdp⟩

/-- Radius and direction derivatives obtained from the full-symbol position equation. -/
theorem pilotGrazing_radial_angular_deriv {y p : ℝ → Space3} {v V t : ℝ}
    (hy : y t ≠ 0) (hp : p t ≠ 0)
    (hd : HasDerivAt y ((v / ‖p t‖) • p t - V • grazingUnitRadius (y t)) t) :
    HasDerivAt (fun t => ‖y t‖)
      (v * (⟪grazingUnitRadius (y t), p t⟫_ℝ / ‖p t‖) - V) t ∧
    HasDerivAt (fun t => StationPlacement.direction (y t))
      ((v / (‖y t‖ * ‖p t‖)) • grazingAngularPart (y t) (p t)) t := by
  have hn := grazingUnitRadius_norm hy
  have hr := norm_ne_zero_iff.mpr hy
  have hm := norm_ne_zero_iff.mpr hp
  have hRadius := norm_hasDerivAt hy hd
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hRadius
  have hRadius' : HasDerivAt (fun t => ‖y t‖)
      (v * (⟪grazingUnitRadius (y t), p t⟫_ℝ / ‖p t‖) - V) t := by
    exact hRadius.congr_deriv (by ring)
  refine ⟨hRadius', ?_⟩
  have h := (hRadius'.inv hr).smul hd
  unfold StationPlacement.direction
  refine h.congr_deriv ?_
  ext i
  simp [grazingAngularPart, grazingUnitRadius, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
    real_inner_smul_left]
  field_simp
  try simp
  ring

end QG.Scalar.Laboratory.NativePilotAdmission
