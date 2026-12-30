import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenAngular

/-! The marked vacuum radiative profile in the original regular Bondi move. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open QG.Canonical.Null (Diamond Bondi polarGauge tangentBlock)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Topology ContDiff InnerProductSpace Interval

namespace QG.Scalar.Laboratory

open private stationFlatScreen_chart stationFlatScreen_ward_scalar
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenBase
open private stationFlatScreenPoint stationFlatScreenDifference stationFlatScreen_ratio
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenDifference
open private stationFlatScreenBlock stationFlatScreenBlock_round stationFlatScreenBlock_difference
  stationFlatScreenBlock_continuous stationFlatScreen_dot_continuous stationFlatScreen_matched_dot_continuous
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatScreenAngular
open private rayDisplacement rayDisplacement_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private screenVariation from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private continuous_tensorHarmonic_on_sphere tensorHarmonic_screen_properties
  from QG.Scalar.Measurements.Area.Traces.TensorTrace
open private matchedTensorProfile_eq_primitive from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFlux

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {θ : ℝ} {z : Amp} {I : Band} {U : ℝ → Rays}

private theorem stationFlatScreen_tensorT_eq {f g : ℝ → ℝ} {b r C : ℝ}
    (hr : r ∈ Ioc 0 b) (hg : IntervalIntegrable g volume 0 r)
    (h : ∀ t ∈ Ioc 0 b, f t = g t + C*t) :
    tensorT f r = tensorT g r := by
  have he : (∫ t in 0..r, f t) = ∫ t in 0..r, g t + C*t := by
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t ht => h t
      ⟨(uIoc_of_le hr.1.le ▸ ht).1,(uIoc_of_le hr.1.le ▸ ht).2.trans hr.2⟩
  have hC : Continuous (fun t : ℝ => C*t) := continuous_const.mul continuous_id
  rw [tensorT,tensorT,h r hr,he,intervalIntegral.integral_add hg (hC.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id]
  field_simp [hr.1.ne']
  ring

private theorem stationFlatScreen_modes
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,θ) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z)
    (hzA : Annular z) (hI : 2 * I.center = b) (hU : Canonical.FlatCone.RaysAt c I z U)
    (ξ : Four → Four) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field (faceWardVariation D w) ξ
    polarGauge D.q D.patch ξ v → Bondi D v.1 →
    ∀ j : ModeIndex, j.type ≠ .scalar → ∃ C : ℝ, ∀ r ∈ Ioc 0 b,
      stationFluxMode D v j r = r * matchedScreenStrain c modes z U j r + C*r := by
  intro D v hP hBondi j hj
  obtain ⟨q₀,hRatio⟩ := stationFlatScreen_ratio P hχ hz B hB w hw hzA hI hU ξ hP hBondi
  let Z := stationFlatScreenDifference b U ξ q₀
  let K (n : Angle) := dot3 (stationFlatScreenBlock Z b n.val) (tensorHarmonic modes j n.val)
  have hb : 0 < b := D.regular.2.2.2.2.1
  have hξ (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) :
      ContDiffAt ℝ 1 ξ (stationFlatScreenPoint b (n,r)) := by
    obtain ⟨ha,hchart⟩ := stationFlatScreen_chart P hχ hz r hr
    rw [show stationFlatScreenPoint b (n,r) = radialMap D.q (0,r) n from (hchart n).1.symm]
    exact hP.1 _ ha n hn 1
  have hZ (n : Space3) (hn : ‖n‖ = 1) (r : ℝ) (hr : r ∈ Ioc 0 b) :
      ContDiffAt ℝ 1 (fun m => Z (m,r)) n := by
    have hJ : ContDiffAt ℝ 1 (fun m => rayDisplacement U (m,r)) n :=
      (rayDisplacement_contDiffAt hU (n,r) (by rw [hn]; exact zero_lt_one) hr.1).comp n
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hp : ContDiff ℝ 1 (fun m : Space3 => stationFlatScreenPoint b (m,r)) := by
      unfold stationFlatScreenPoint
      fun_prop
    exact (((hξ n hn r hr).comp n hp.contDiffAt).sub hJ).sub contDiffAt_const
  have hK : Continuous K := stationFlatScreen_dot_continuous
    (stationFlatScreenBlock_continuous (fun n => hZ n.val (mem_sphere_zero_iff_norm.mp n.property)
      b ⟨hb,le_rfl⟩)) (continuous_tensorHarmonic_on_sphere modes j)
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hKi : Integrable K solid :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(∫ n, K n ∂solid) / c.kappa, fun r hr => ?_⟩
  let S (n : Angle) := tensorHarmonic modes j n.val
  let F (n : Angle) := dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a)
    n.val r) 0) (S n)
  have hFc : Continuous F := stationFlatScreen_matched_dot_continuous hzA hU modes j hr.1
  have hFi : Integrable F solid := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (n : Angle) : (r ^ 2)⁻¹ * dot3 (QG.Canonical.Null.tangentBlock D v.1 (0,r) n.val) (S n) =
      F n + K n := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hDiff := stationFlatScreenBlock_difference P hχ hz B hB w hw hI hU
      (q₀ := q₀) n hr ((hξ n.val hn r hr).differentiableAt one_ne_zero)
    have hh := congrArg (fun T => dot3 T (S n)) hDiff
    change dot3 _ (S n) = dot3 (stationFlatScreenBlock Z r n.val) (S n) at hh
    rw [QG.Geometry.dot3_scale,QG.Geometry.dot3_sub_left,
      stationFlatScreenBlock_round
        (fun m hm t ht => (hZ m hm t ht).differentiableAt one_ne_zero) hRatio modes j n hr] at hh
    have hTr := (tensorHarmonic_screen_properties modes j hn).2.2.2
    have hF : F n = (r^2)⁻¹ * dot3 (screenVariation c I z U n.val r) (S n) :=
      matchedSky_shapeVariation_dot hzA hU n hr.1 hTr
    rw [mul_sub, ← hF] at hh
    exact sub_eq_iff_eq_add'.mp hh
  have hInt := integral_congr_ae (μ := solid) (ae_of_all _ he)
  rw [integral_const_mul,integral_add hFi hKi] at hInt
  simp only [stationFluxMode,hj,ite_false,readTensor,matchedScreenStrain]
  change (∫ n : Angle, dot3 (QG.Canonical.Null.tangentBlock D v.1 (0,r) n.val) (S n) ∂solid) / (c.kappa * r) =
    r * ((∫ n, F n ∂solid) / c.kappa) + ((∫ n, K n ∂solid) / c.kappa) * r
  have hκ := (QG.Geometry.kappa_pos c).ne'
  field_simp [hκ,hr.1.ne'] at hInt ⊢
  linear_combination hInt

/-- The moved Ward variation yields the canonical flat profile at every
physical radius, including the rim. -/
theorem stationFlatScreen_profile
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,θ) 0)
    (B : StationaryEnergy c) (hB : e.lift = B.lift) (w : Label) (hw : amplitude c.hbar w =ᵐ[volume] z)
    (hzA : Annular z) (hI : 2 * I.center = b) (hU : Canonical.FlatCone.RaysAt c I z U)
    (ξ : Four → Four) :
    let D := P.realize hχ hz
    let v := movePoints D.g D.field (faceWardVariation D w) ξ
    polarGauge D.q D.patch ξ v → Bondi D v.1 →
    ∀ j r, r ∈ Ioc 0 b → transformShape (stationFluxMode D v) j r =
      Canonical.FlatCone.profile c modes z U j r := by
  intro D v hP hBondi j r hr
  by_cases hj : j.type = .scalar
  · rw [flatScalarModeTrace_eq_profile hzA hU hj hr.1]
    simp only [transformShape,stationFluxMode,hj,ite_true,flatScalarModeTrace,hI]
    congr 1
    unfold readScalar
    apply integral_congr_ae
    refine ae_of_all _ fun n => ?_
    obtain ⟨_,hchart⟩ := stationFlatScreen_chart P hχ hz r hr
    have hφ := (seedVacuum_diamondFields D rfl).2.1
    change v.2 (radialMap D.q (0,r) n.val) * modes.atMode j n.val = _
    rw [(hchart n.val).1]
    change ((faceWardVariation D w).2 (b-r,r • n.val) +
      fderiv ℝ D.field (b-r,r • n.val) (ξ (b-r,r • n.val))) * modes.atMode j n.val = _
    rw [hφ,stationFlatScreen_ward_scalar D w hw]
    simp
  · rw [matchedTensorProfile_eq_primitive c modes z U hj]
    simp only [transformShape,hj,ite_false]
    obtain ⟨C,hC⟩ := stationFlatScreen_modes P hχ hz B hB w hw hzA hI hU ξ hP hBondi j hj
    apply stationFlatScreen_tensorT_eq hr _ hC
    exact ((QG.Scalar.Measurements.Area.Cone.matchedSky_tensorRadiusStrain_continuousOn hzA hU modes j).mono
      (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1.le

end QG.Scalar.Laboratory
