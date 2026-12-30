import QG.Scalar.Measurements.Area.Traces.ScalarDuality

/-! The marked Cartesian amplitude of a compactly supported radial test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Cone

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records QG.Scalar.Barriers
open QG.Scalar.Evaporation.TerminalAngularTranslation

open private radialWave coefficientLp coefficientLp_ae radialWave_memLp
  synth_chart_ae ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private tipFactor_dipoleRadial from QG.Scalar.Measurements.Area.Traces.ScalarDuality

set_option autoImplicit false

local instance : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

/-- The time-marked amplitude is the radial inverse applied to the fully
lowered test, times its scalar or tensor angular mode. -/
theorem stationFlat_modeAmp_cartesian (c : Constants) (I : Band) (j : ModeIndex)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    modeAmp c I j g =ᵐ[volume] fun k i =>
      dipoleRadial c I (transform1 (lowerAll j.degree g)) ‖k‖ *
        (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ) := by
  let u := lowerAll j.degree g
  let T := 2*I.center
  let w := coefficientLp c j g
  have hm := radialWave_memLp c ((gramData_of_smooth_compact hg hc).lowerAll j.degree)
  have hw := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae
    (coefficientLp_ae c j hm)
  apply ae_cart_of_ae_polar
  filter_upwards [synth_chart_ae T j w, hw] with q hq hCoeff
  change w q.2 = radialWave c u q.2.val at hCoeff
  change areaEnclosureTipChart T (modeAmp c I j g) q = w q.2 • solidModeVector modes j q.1 at hq
  rw [tipChart_factor, hCoeff, ← tipFactor_dipoleRadial c I u q, mul_smul] at hq
  have hPolar := smul_right_injective RealFrameFibre (tipFactor_ne_zero T q) hq
  have hRadius := tip_polar_radius q
  have hDirection : ‖polarPoint q‖⁻¹ • polarPoint q = q.1.val := by
    rw [hRadius]
    change q.2.val⁻¹ • (q.2.val • q.1.val) = _
    rw [smul_smul, inv_mul_cancel₀ q.2.property.ne', one_smul]
  funext i
  change _ = dipoleRadial c I (transform1 u) ‖polarPoint q‖ *
    (angularFiber modes j (‖polarPoint q‖⁻¹ • polarPoint q) i : ℂ)
  rw [hDirection, hRadius]
  exact congrArg (fun v : RealFrameFibre => v i) hPolar

end QG.Scalar.Measurements.Area.Cone
