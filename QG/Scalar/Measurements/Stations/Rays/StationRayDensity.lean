import QG.Scalar.Measurements.Stations.Rays.StationRayMode
import QG.Scalar.Measurements.Stations.Rays.StationRayPacket
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatFluxCartesian
import QG.Scalar.BlackHoles.Evaporation.Observations.EarModes
import QG.Scalar.Measurements.Area.Traces.Modes

/-! The annular density of a marked angular row. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone QG.Scalar.Records QG.Scalar.Barriers
open QG.Scalar.Evaporation QG.Scalar.Evaporation.TerminalAngularTranslation

open private rayScalar from QG.Scalar.Measurements.Stations.Rays.StationRayMode
open private radialWave coefficientLp coefficientLp_ae radialWave_memLp synth rep
  synth_chart_ae ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private tipFactor_dipoleRadial from QG.Scalar.Measurements.Area.Traces.ScalarDuality

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem stationRay_mode_cartesian (c : Constants) (I : Band) (j : ModeIndex)
    {g : ℝ → ℝ} (hg : GramData g) :
    stationRayMode c I j g =ᵐ[volume] fun k i =>
      (Real.sqrt c.hbar : ℂ) * (dipoleRadial c I (transform1 g) ‖k‖ *
        (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ)) := by
  let : SigmaFinite areaRadialMeasure :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [map_comap_subtype_coe measurableSet_Ioi]
      infer_instance)
  let T := 2*I.center
  let v := coefficientLp c rayScalar g
  have hm : MemLp (modeCoefficient c rayScalar g) 2 areaRadialMeasure := radialWave_memLp c hg
  have hv := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae
    (coefficientLp_ae c rayScalar hm)
  have hRep : rep (synth T j v) =ᵐ[volume] fun k i =>
      dipoleRadial c I (transform1 g) ‖k‖ * (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ) := by
    apply ae_cart_of_ae_polar
    filter_upwards [synth_chart_ae T j v, hv] with q hq hCoeff
    change v q.2 = radialWave c g q.2.val at hCoeff
    rw [tipChart_factor, hCoeff, ← tipFactor_dipoleRadial c I g q, mul_smul] at hq
    have hPolar := smul_right_injective RealFrameFibre (tipFactor_ne_zero T q) hq
    have hRadius := tip_polar_radius q
    have hDirection : ‖polarPoint q‖⁻¹ • polarPoint q = q.1.val := by
      rw [hRadius]
      change q.2.val⁻¹ • (q.2.val • q.1.val) = _
      rw [smul_smul, inv_mul_cancel₀ q.2.property.ne', one_smul]
    funext i
    rw [hDirection, hRadius]
    exact congrArg (fun f : RealFrameFibre => f i) hPolar
  filter_upwards [hRep] with k hk
  funext i
  change (Real.sqrt c.hbar : ℂ) * rep (synth T j v) k i = _
  rw [hk]

/-- A compact annular amplitude induces a smooth real primitive for the
imaginary marked-mode pairing on the line. -/
theorem stationRayDensity (c : Constants) (I : Band) (j : ModeIndex)
    {z : Amp} (hz : Annular z) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
        (∫ x, deriv h x * g x) = (pairAmp z (stationRayMode c I j g)).im := by
  obtain ⟨_, hzSmooth, a, b, ha, _, hzOff⟩ := hz
  let w (k : Space3) : ℂ := (Real.sqrt c.hbar : ℂ) *
    ∑ i, conj (z k i) * dipoleRadial c I (fun _ => 1) ‖k‖ *
      (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ)
  have hOff (k : Space3) (hk : ‖k‖ ∉ Icc a b) : w k = 0 := by
    simp [w, hzOff k hk]
  have hw : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) ha] with k hk
      have hk' : ‖k‖ < a := by simpa only [Metric.mem_ball, dist_zero_right] using hk
      exact hOff k (fun h => hk'.not_ge h.1)
    · have hkNorm : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      have hkPos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hDir : ContinuousAt (fun p : Space3 => ‖p‖⁻¹ • p) k :=
        (continuous_norm.continuousAt.inv₀ hkNorm).smul continuousAt_id
      have hDirNe : ‖k‖⁻¹ • k ∈ {p : Space3 | p ≠ 0} :=
        smul_ne_zero (inv_ne_zero hkNorm) hk
      have hOpen : IsOpen {p : Space3 | p ≠ 0} := isClosed_singleton.isOpen_compl
      have hRad : ContinuousAt (fun p : Space3 => dipoleRadial c I (fun _ => 1) ‖p‖) k := by
        have hDen : (Real.sqrt (2*c.hbar*‖k‖) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity [c.quantum, hkPos])).ne'
        unfold dipoleRadial cis
        exact ContinuousAt.div (by fun_prop) (by fun_prop) hDen
      refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ => ?_)
      have hZ : ContinuousAt (fun p : Space3 => conj (z p i)) k :=
        Complex.continuous_conj.continuousAt.comp' (hzSmooth i 0).continuous.continuousAt
      have hFiber := (angularFiber_continuousOn modes j i).continuousAt (hOpen.mem_nhds hDirNe)
      have hRealAng : ContinuousAt (fun p : Space3 => angularFiber modes j (‖p‖⁻¹ • p) i) k :=
        hFiber.comp' (f := fun p : Space3 => ‖p‖⁻¹ • p) hDir
      have hAng : ContinuousAt (fun p : Space3 => (angularFiber modes j (‖p‖⁻¹ • p) i : ℂ)) k :=
        Complex.continuous_ofReal.continuousAt.comp'
          (f := fun p : Space3 => angularFiber modes j (‖p‖⁻¹ • p) i) hRealAng
      exact (hZ.mul hRad).mul hAng
  have hc : HasCompactSupport w := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
    intro k hk
    have hk' : ¬ ‖k‖ ≤ b := by simpa only [Metric.mem_closedBall, dist_zero_right] using hk
    exact hOff k (fun h => hk' h.2)
  obtain ⟨h, hh, hPacket⟩ := stationRayPacket hw hc
  refine ⟨h, hh, fun g hg hgs => ?_⟩
  have hPair : pairAmp z (stationRayMode c I j g) =
      ∫ k : Space3, w k * transform1 g (2*‖k‖) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [stationRay_mode_cartesian c I j hg] with k hk
    rw [hk]
    dsimp only [w]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold dipoleRadial
    ring
  rw [hPair]
  exact hPacket g hg.continuous hgs

end QG.Scalar.Measurements.Stations
