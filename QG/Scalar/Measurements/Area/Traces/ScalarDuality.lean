import QG.Scalar.Measurements.Area.Traces.Flux

/-! The scalar part of modewise physical duality. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.BH ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Records QG.Scalar.Barriers
open QG.Scalar.Evaporation.TerminalAngularTranslation

open private radialWave radialScale coefficientLp coefficientLp_ae radialWave_memLp
  synth_chart_ae ae_cart_of_ae_polar from QG.Scalar.Measurements.Area.Traces.Modes
open private tipChart_factor tipFactor tipFactor_ne_zero from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private polarPoint from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private tip_polar_radius from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private fourierFactor annularScalar phaseTime from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private scalarRayKernelD scalarRayWeight from QG.Scalar.Measurements.Area.Traces.ScalarTrace
open private positive_fourier_integral dipole_fourier_constant dipole_density_constant
  conj_cis from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private derivativeProjection derivativeProjection_eq scalarPlaneFlux_otherBand from
  QG.Scalar.Measurements.Area.Traces.Flux

local instance scalarDualityRadial : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private theorem tipFactor_dipoleRadial (c : Constants) (I : Band) (u : ℝ → ℝ)
    (q : Angle × Ioi (0 : ℝ)) :
    tipFactor (2*I.center) q * dipoleRadial c I (transform1 u) q.2.val =
      radialWave c u q.2.val := by
  let p := q.2.val
  let T := 2*I.center
  have hphase : Complex.exp (-Complex.I * (T*p : ℝ)) *
      Complex.exp (Complex.I * (p*T : ℝ)) = 1 := by
    rw [← Complex.exp_add, mul_comm p T, neg_mul, neg_add_cancel, Complex.exp_zero]
  have hi : (-Complex.I : ℂ) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  change ((-Complex.I * (p : ℂ)) * Complex.exp (-Complex.I * (T*p : ℝ))) *
    (4 * (Complex.I * Complex.exp (Complex.I * (p*T : ℝ))) * transform1 u (2*p) /
      Real.sqrt (2*c.hbar*p)) = ((4*p/Real.sqrt (2*c.hbar*p) : ℝ) : ℂ) * transform1 u (2*p)
  push_cast
  calc
    _ = ((-Complex.I)*Complex.I) *
        (Complex.exp (-Complex.I * (T*p : ℝ)) * Complex.exp (Complex.I * (p*T : ℝ))) *
        (4 * (p : ℂ) / Real.sqrt (2*c.hbar*p) * transform1 u (2*p)) := by push_cast; ring
    _ = _ := by rw [hi, hphase, one_mul, one_mul]

private theorem modeAmp_cartesian_otherBand (c : Constants) (I : Band) {J : Band} {Y : Profile}
    (hY : smoothList Y J.range) (j : ModeIndex) :
    modeAmp c I j (transformShape Y j) =ᵐ[volume] fun k i =>
      dipoleRadial c I (transform1 (lowerAll j.degree (transformShape Y j))) ‖k‖ *
        (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ) := by
  let f := transformShape Y j
  let u := lowerAll j.degree f
  let T := 2*I.center
  let w := coefficientLp c j f
  have hm := radialWave_memLp c (transformed_lowerAll_data hY j).1
  have hw := (Measure.quasiMeasurePreserving_snd (μ := solid) (ν := areaRadialMeasure)).ae
    (coefficientLp_ae c j hm)
  apply ae_cart_of_ae_polar
  filter_upwards [synth_chart_ae T j w, hw] with q hq hCoeff
  change w q.2 = radialWave c u q.2.val at hCoeff
  change areaEnclosureTipChart T (modeAmp c I j f) q = w q.2 • solidModeVector modes j q.1 at hq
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

private theorem scalarRadial_pair (c : Constants) (I : Band) (z : Amp) (j : ModeIndex)
    {g : ℝ → ℝ} (hg : Continuous g) (hgi : Integrable g)
    (hgb : HasCompactSupport g) (hu : Integrable (lowerAll j.degree g)) (k : Space3) :
    (fourierFactor : ℂ) * (∫ r, derivativeProjection c I z j k r * (g r : ℂ)) =
      (c.hbar : ℂ) * Complex.I *
        conj (conj (z k sc) * (dipoleRadial c I (transform1 (lowerAll j.degree g)) ‖k‖ *
          (modes.atMode j (‖k‖⁻¹ • k) : ℂ))) := by
  by_cases hk : k = 0
  · subst k
    simp [derivativeProjection, scalarRayKernelD, scalarRayWeight, annularScalar, dipoleRadial]
  · have hpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    let P (t : ℝ) := cis (2*‖k‖*t)
    let Y : ℂ := (modes.atMode j (‖k‖⁻¹ • k) : ℂ)
    let C : ℂ := ((4*Real.pi : ℝ) : ℂ) * Y * (phaseTime k (2*I.center) * annularScalar c z k)
    have hP : Continuous P := by unfold P cis; fun_prop
    obtain ⟨M, hM⟩ := hgb.exists_bound_of_continuous hg
    have hPair := lowerAll_pair j.degree hg hgi hM hP (fun t => (norm_cis (2*‖k‖*t)).le)
    have hFourier :
        (∫ r, (g r : ℂ) * raiseAll j.degree P r) =
          (Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 (lowerAll j.degree g) (2*‖k‖)) := by
      rw [← hPair]
      simpa only [P, mul_comm] using positive_fourier_integral hu ‖k‖
    have hPoint (r : ℝ) : derivativeProjection c I z j k r * (g r : ℂ) =
        C * ((g r : ℂ) * raiseAll j.degree P r) := by
      rw [derivativeProjection_eq c I z j hk r]
      dsimp only [C, P, Y]
      ring
    have hA : annularScalar c z k =
        ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc := by
      have h := congrArg Complex.ofReal (dipole_density_constant c ‖k‖ hpos)
      push_cast at h
      rw [annularScalar, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, mul_div_right_comm, h]
    have hC := congrArg Complex.ofReal dipole_fourier_constant
    rw [show solid.real univ = 4*Real.pi from QG.Geometry.angular_mass] at hC
    push_cast at hC
    simp_rw [hPoint, integral_const_mul, hFourier]
    unfold C phaseTime dipoleRadial Y
    rw [hA]
    simp only [map_mul, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, map_ofNat, Complex.conj_I,
      conj_cis, neg_mul]
    calc
      _ = ((fourierFactor : ℂ) * (4*Real.pi) * (Real.sqrt (2*Real.pi) : ℂ)) *
          ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * z k sc *
          (modes.atMode j (‖k‖⁻¹ • k) : ℂ) * cis (-(‖k‖*(2*I.center))) *
          conj (transform1 (lowerAll j.degree g) (2*‖k‖)) := by push_cast; ring
      _ = _ := by
        rw [hC]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Scalar mode duality for a test supported in an arbitrary positive band,
with the launch and the inverse marked at the original band. -/
theorem markedModeInverse_scalarFlux_otherBand (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {J : Band} {Y : Profile} (hY : smoothList Y J.range) {j : ModeIndex} (hj : j.type = .scalar) :
    let g := transformShape Y j
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) =
      c.hbar * (pairAmp z ((markedModeInverse c I).mode j g)).im := by
  dsimp only
  let g := transformShape Y j
  let u := lowerAll j.degree g
  have hsc : g = Y j := by simp [g, transformShape, hj]
  obtain ⟨K, hK, hKI, hYK⟩ := hY.1
  have hs : tsupport g ⊆ J.range := by rw [hsc]; exact (hYK j).trans hKI
  have hgc : Continuous g := by rw [hsc]; exact (hY.2.1 j 0).continuous
  have hgb : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure (by rw [hsc]; exact hYK j)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgb
  have hu : Integrable u := ((transformed_lowerAll_data hY j).1).integrable
  let F (r : ℝ) := deriv (flatScalarModeTrace c modes I z j) r * g r
  obtain ⟨hF, hFI⟩ := scalarPlaneFlux_otherBand c I hz j hgc hs
  have hLocal (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (Canonical.FlatCone.profile c modes z U j) r * g r = F r := by
    unfold F
    congr 1
    apply EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact flatScalarModeTrace_eq_profile hz hU hj ht
  have hSet : (∫ r in Ioi (0 : ℝ), F r) = ∫ r, F r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    have hBand : r ∉ J.range := fun hm => hr <| show 0 < r from
      (sub_pos.mpr J.inside.2).trans hm.1
    have hgzero := image_eq_zero_of_notMem_tsupport (f := g) (fun h => hBand (hs h))
    simp [F, hgzero]
  refine ⟨hF.integrableOn.congr_fun (fun r hr => (hLocal r hr).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hLocal, hSet, hFI]
  have hPair : pairAmp z (modeAmp c I j g) =
      ∫ k : Space3, conj (z k sc) *
        (dipoleRadial c I (transform1 u) ‖k‖ * (modes.atMode j (‖k‖⁻¹ • k) : ℂ)) := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [modeAmp_cartesian_otherBand c I hY j] with k hk
    rw [show modeAmp c I j g k = _ from hk]
    simp only [angularFiber, hj, ite_true]
    apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
    intro a _ ha
    rcases a with ⟨m,n⟩ | a
    · simp
    · exact False.elim (ha (by cases a; rfl))
  change _ = c.hbar * (pairAmp z (modeAmp c I j g)).im
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [scalarRadial_pair c I z j hgc hgi hgb hu]
  rw [integral_const_mul, integral_conj, ← hPair, mul_assoc]
  simp [Complex.mul_re]

/-- Scalar component of the physical mode duality, for the same supplied
annular ray family and the same marked inverse in every degree. -/
theorem markedModeInverse_scalarFlux (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {Y : Profile} (hY : smoothList Y I.range) {j : ModeIndex} (hj : j.type = .scalar) :
    let g := transformShape Y j
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) =
      c.hbar * (pairAmp z ((markedModeInverse c I).mode j g)).im :=
  markedModeInverse_scalarFlux_otherBand c I hz hU hY hj

end QG.Scalar.Measurements.Area.Cone
