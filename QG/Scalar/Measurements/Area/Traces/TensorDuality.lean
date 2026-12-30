import QG.Scalar.Measurements.Area.Traces.TensorPacket
import QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
import QG.Scalar.Measurements.Area.Traces.ScalarDuality

/-! Physical tensor flux for arbitrary positive test bands. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Measurements.Area.Cone
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Barriers

open private fourierFactor phaseTime from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private positive_fourier_integral dipole_fourier_constant dipole_density_constant conj_cis
  from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private positionDensity flightPhase from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private tensorMomentumDensity tensorAnnularWeight tensorAnnularWeight_data positionDensity_eq_scale
  from QG.Scalar.Measurements.Area.Traces.TensorOpticalFourier
open private packetPlane packetPlane_continuous freePacket freePacket_data freePacket_memLp
  raiseAll_freePacket from QG.Scalar.Measurements.Area.Traces.TensorPacket
open private tensorMaster tensorMasterSpeed tensorMaster_hasDeriv from QG.Scalar.Measurements.Area.Traces.TensorMaster
open private raiseAll_memLp from QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
open private modeAmp_cartesian_otherBand from QG.Scalar.Measurements.Area.Traces.ScalarDuality
open private smoothList_mode_data smoothList_band_order LineData LineData.mem transform_lineData
  tensorT_zero_below from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem tensorPacket_pair_integral {w : Space3 → ℂ} (hw : Continuous w)
    {b B : ℝ} (hW : ∀ k : Space3, b < ‖k‖ → w k = 0)
    {u : ℝ → ℝ} (hu : Continuous u) (huI : Integrable u)
    (hu₀ : ∀ r ≤ 0, u r = 0) (huB : ∀ r > B, u r = 0) :
    (∫ r : ℝ, (u r : ℂ) * freePacket w r) =
      ∫ k : Space3, w k * ((Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 u (2*‖k‖))) := by
  let F (p : Space3 × ℝ) := w p.1 * (packetPlane p.1 p.2 * (u p.2 : ℂ))
  have hF : Integrable F ((volume : Measure Space3).prod volume) := by
    have hc : Continuous F := (hw.comp continuous_fst).mul
      (packetPlane_continuous.mul (Complex.continuous_ofReal.comp (hu.comp continuous_snd)))
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro ((isCompact_closedBall (0 : Space3) b).prod
      (isCompact_Icc (a := 0) (b := B)))
    intro p hp
    by_cases hk : b < ‖p.1‖
    · simp [F, hW _ hk]
    · have hr : p.2 ∉ Icc 0 B := fun h => hp ⟨by simpa using le_of_not_gt hk, h⟩
      have hz : u p.2 = 0 := by
        by_cases h₀ : p.2 ≤ 0
        · exact hu₀ _ h₀
        · exact huB _ (lt_of_not_ge (fun h => hr ⟨le_of_not_ge h₀, h⟩))
      simp [F, hz]
  change (∫ r : ℝ, (u r : ℂ) * freePacket w r) =
    ∫ k : Space3, w k * ((Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 u (2*‖k‖)))
  calc
    _ = ∫ r : ℝ, ∫ k : Space3, F (k,r) := by
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        change (u r : ℂ) * (∫ k : Space3, w k * packetPlane k r) = ∫ k : Space3, F (k,r)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun k => by dsimp [F]; ring
    _ = ∫ k : Space3, ∫ r : ℝ, F (k,r) := (integral_integral_swap hF).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        simp only [F, integral_const_mul, packetPlane, positive_fourier_integral huI]

private theorem tensorWeight_pair (c : Constants) (I : Band) (z : Amp)
    {j : ModeIndex} (hj : j.type ≠ .scalar) (u : ℝ → ℝ) (k : Space3) :
    tensorAnnularWeight c I z j k *
        ((Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 u (2*‖k‖))) =
      (c.hbar : ℂ) * Complex.I *
        conj (∑ i : Component, conj (z k i) *
          (dipoleRadial c I (transform1 u) ‖k‖ *
            (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ))) := by
  let Y (i l : Axis) := (tensorHarmonic modes j (‖k‖⁻¹ • k) i l : ℂ)
  let C : ℂ := ∑ i : Axis, ∑ l : Axis, Y i l * z k (tt i l)
  let D := dipoleRadial c I (transform1 u) ‖k‖
  have hRight : (∑ i : Component, conj (z k i) *
      (D * (angularFiber modes j (‖k‖⁻¹ • k) i : ℂ))) = D * conj C := by
    simp only [C, Y, angularFiber, hj, ite_false, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero,
      map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, tt]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hLeft : tensorAnnularWeight c I z j k =
      ((fourierFactor*(4*Real.pi) : ℝ) : ℂ) * phaseTime k (2*I.center) *
        ((Real.sqrt (c.hbar * ‖k‖)/(Real.sqrt 2 * ‖k‖) : ℝ) : ℂ) * C := by
    have hMark : cis (flightPhase k (2*I.center,0)) = phaseTime k (2*I.center) := by
      simp [flightPhase, phaseTime]
    unfold tensorAnnularWeight tensorMomentumDensity
    rw [hMark]
    simp only [positionDensity_eq_scale, C, Y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hLeft, hRight, map_mul, starRingEnd_self_apply]
  by_cases hk : k = 0
  · subst k
    simp [D, dipoleRadial]
  · have hpos := norm_pos_iff.mpr hk
    have hD := congrArg Complex.ofReal (dipole_density_constant c ‖k‖ hpos)
    have hK := congrArg Complex.ofReal dipole_fourier_constant
    rw [show solid.real univ = 4*Real.pi from QG.Geometry.angular_mass] at hK
    push_cast at hD hK ⊢
    rw [hD]
    unfold D dipoleRadial phaseTime
    simp only [map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, Complex.conj_I,
      conj_cis, neg_mul]
    calc
      _ = ((fourierFactor : ℂ) * (4*Real.pi) * (Real.sqrt (2*Real.pi) : ℂ)) *
          ((c.hbar : ℂ) / (Real.sqrt (2*c.hbar*‖k‖) : ℂ)) * C *
          cis (-(‖k‖*(2*I.center))) * conj (transform1 u (2*‖k‖)) := by ring
      _ = _ := by
        rw [hK]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- The matched tensor profile pairs on the full positive ray against the
entire transformed test, including the reciprocal tail outside its band. -/
theorem markedModeInverse_tensorFlux_otherBand (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    {J : Band} {Y : Profile} (hY : smoothList Y J.range) {j : ModeIndex} (hj : j.type ≠ .scalar) :
    let g := transformShape Y j
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) =
      c.hbar * (pairAmp z ((markedModeInverse c I).mode j g)).im := by
  dsimp only
  let g := transformShape Y j
  let u := lowerAll j.degree g
  let w := tensorAnnularWeight c I z j
  let F := freePacket w
  let S := raiseAll j.degree F
  obtain ⟨hw,a,b,ha,hab,hW⟩ := tensorAnnularWeight_data c I hz j
  have hwB (k : Space3) (h : b < ‖k‖) : w k = 0 := hW k fun h' => h.not_ge h'.2
  have hwI : Integrable w := hw.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
      (fun k hk => hwB k (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hk)))
  have hDeg : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
  obtain ⟨hg, A, hA⟩ := transformed_continuous_bounded hY j
  obtain ⟨hY₁,hYA,hYB⟩ := smoothList_mode_data hY j
  obtain ⟨hJA,hJAB⟩ := smoothList_band_order J
  have hgLp : MemLp g 2 volume := by
    simpa only [g, transformShape, hj, ite_false] using
      LineData.mem (transform_lineData hJA hJAB hY₁ hYA hYB).2
  have hg₀ (r : ℝ) (hr : r ≤ 0) : g r = 0 := by
    simp only [g, transformShape, hj, ite_false]
    exact tensorT_zero_below hJA.le hYA (hr.trans hJA.le)
  obtain ⟨hu,hu₀,huB⟩ := transformed_lowerAll_data hY j
  obtain ⟨hF,hM⟩ := freePacket_data hwI
  have hFLp := freePacket_memLp hw hwI ha hW
  have hSLp : MemLp S 2 volume := raiseAll_memLp j.degree hF hFLp hM
  have hgC : MemLp (fun r => (g r : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hgLp
  have hProd : Integrable (fun r => (g r : ℂ) * S r) := hgC.integrable_mul hSLp
  have hPhys (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (Canonical.FlatCone.profile c modes z U j) r * g r = ((g r : ℂ) * S r).re := by
    have hLocal : deriv (Canonical.FlatCone.profile c modes z U j) r =
        deriv (fun r => tensorMaster j.degree w r) r := by
      apply EventuallyEq.deriv_eq
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact tensorProfile_eq_master c I hz hU j hj ht
    rw [hLocal, (tensorMaster_hasDeriv hDeg hwI (ha.trans hab).le hwB r).deriv]
    simp only [S, F, raiseAll_freePacket j.degree hwI, tensorMasterSpeed, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hFull : (∫ r in Ioi (0 : ℝ), ((g r : ℂ) * S r).re) =
      ∫ r, ((g r : ℂ) * S r).re := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    simp [hg₀ r (le_of_not_gt hr)]
  refine ⟨(Complex.reCLM.integrable_comp hProd).integrableOn.congr_fun
    (fun r hr => (hPhys r hr).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hPhys, hFull]
  have hRe := integral_re (𝕜 := ℂ) hProd
  simp only [RCLike.re_eq_complex_re] at hRe
  rw [hRe]
  change (∫ r, (g r : ℂ) * raiseAll j.degree F r).re = _
  rw [← lowerAll_pair_memLp j.degree hg hgLp hA hF hFLp hM]
  change (∫ r, (u r : ℂ) * freePacket w r).re = _
  rw [tensorPacket_pair_integral hw hwB hu.continuous hu.integrable hu₀ huB]
  have hPair :
      (∫ k : Space3, w k *
        ((Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 u (2*‖k‖)))) =
      (c.hbar : ℂ) * Complex.I * conj (pairAmp z (modeAmp c I j g)) := by
    unfold pairAmp
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [modeAmp_cartesian_otherBand c I hY j] with k hk
    rw [show modeAmp c I j g k = _ from hk]
    exact tensorWeight_pair c I z hj u k
  rw [hPair]
  change ((c.hbar : ℂ) * Complex.I * conj (pairAmp z (modeAmp c I j g))).re =
    c.hbar * (pairAmp z (modeAmp c I j g)).im
  rw [mul_assoc, Complex.re_ofReal_mul]
  simp [Complex.mul_re]

/-- One matched ray family for each annular input supplies all mode tests. -/
theorem markedModeInverse_modeDuality_of_rays (c : Constants) (I : Band)
    (rays : ∀ z, Annular z → ∃ U, Canonical.FlatCone.RaysAt c I z U) :
    (markedModeInverse c I).ModeDuality modes := by
  intro z hz
  obtain ⟨U,hU⟩ := rays z hz
  refine ⟨U,hU,fun Y hY j => ?_⟩
  by_cases hj : j.type = .scalar
  · exact markedModeInverse_scalarFlux_otherBand c I hz hU hY hj
  · exact markedModeInverse_tensorFlux_otherBand c I hz hU hY hj

end QG.Scalar.Measurements.Area.Cone
