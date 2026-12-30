import QG.Scalar.Measurements.Area.Traces.TensorDuality
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatFluxCartesian
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMode

/-! Modewise flat flux against an arbitrary compact positive-ray test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ComplexConjugate

namespace QG.Scalar.Measurements.Area.Cone

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.Scalar.Measurements.Stations (stationFlatMode_band)

open private fourierFactor from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private scalarPlaneFlux_otherBand from QG.Scalar.Measurements.Area.Traces.Flux
open private scalarRadial_pair from QG.Scalar.Measurements.Area.Traces.ScalarDuality
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial
open private tensorAnnularWeight tensorAnnularWeight_data
  from QG.Scalar.Measurements.Area.Traces.TensorOpticalFourier
open private freePacket freePacket_data freePacket_memLp raiseAll_freePacket
  from QG.Scalar.Measurements.Area.Traces.TensorPacket
open private tensorMaster tensorMasterSpeed tensorMaster_hasDeriv
  from QG.Scalar.Measurements.Area.Traces.TensorMaster
open private raiseAll_memLp from QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
open private tensorPacket_pair_integral tensorWeight_pair from QG.Scalar.Measurements.Area.Traces.TensorDuality

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationFlat_scalarFlux (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) {j : ModeIndex} (hj : j.type = .scalar)
    {J : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ J.range) :
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) = c.hbar * (pairAmp z (modeAmp c I j g)).im := by
  intro f
  let u := lowerAll j.degree g
  let F (r : ℝ) := deriv (flatScalarModeTrace c modes I z j) r * g r
  obtain ⟨hF,hFI⟩ := scalarPlaneFlux_otherBand c I hz j hg.continuous hs
  have hLocal (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : f r = F r := by
    unfold f F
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
    filter_upwards [stationFlat_modeAmp_cartesian c I j hg hc] with k hk
    rw [show modeAmp c I j g k = _ from hk]
    simp only [angularFiber, hj, ite_true]
    apply Finset.sum_eq_single_of_mem sc (Finset.mem_univ sc)
    intro a _ ha
    rcases a with ⟨m,n⟩ | a
    · simp
    · exact False.elim (ha (by cases a; rfl))
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hu := ((gramData_of_smooth_compact hg hc).lowerAll j.degree).integrable
  rw [← Complex.re_ofReal_mul, ← integral_const_mul]
  simp_rw [scalarRadial_pair c I z j hg.continuous hgi hc hu]
  rw [integral_const_mul, integral_conj, ← hPair, mul_assoc]
  simp [Complex.mul_re]

private theorem stationFlat_tensorFlux (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) {j : ModeIndex} (hj : j.type ≠ .scalar)
    {J : Band} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ J.range) :
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) = c.hbar * (pairAmp z (modeAmp c I j g)).im := by
  intro f
  let u := lowerAll j.degree g
  let w := tensorAnnularWeight c I z j
  let F := freePacket w
  let S := raiseAll j.degree F
  obtain ⟨hw,a,b,ha,hab,hW⟩ := tensorAnnularWeight_data c I hz j
  have hwB (k : Space3) (hk : b < ‖k‖) : w k = 0 := hW k fun h' => hk.not_ge h'.2
  have hwI : Integrable w := hw.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
      (fun k hk => hwB k (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hk)))
  have hDeg : 0 < j.degree := (by decide : 0 < 2).trans_le (j.high hj)
  have hgLp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hg.continuous
  have hJA : 0 < J.A := sub_pos.mpr J.inside.2
  have hJB : 0 ≤ J.B := by
    change 0 ≤ J.center + J.width
    linarith [J.inside.1,J.inside.2]
  have hg₀ (r : ℝ) (hr : r ≤ 0) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ((hJA.trans (hs h).1).not_ge hr))
  have hgB (r : ℝ) (hr : J.B < r) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.not_ge hr.le)
  obtain ⟨hu₀,huB⟩ := lowerAll_preserves_support j.degree hJB hg₀ hgB
  have hu := (gramData_of_smooth_compact hg hc).lowerAll j.degree
  obtain ⟨hF,hM⟩ := freePacket_data hwI
  have hFLp := freePacket_memLp hw hwI ha hW
  have hSLp : MemLp S 2 volume := raiseAll_memLp j.degree hF hFLp hM
  have hgC : MemLp (fun r => (g r : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hgLp
  have hProd : Integrable (fun r => (g r : ℂ) * S r) := hgC.integrable_mul hSLp
  have hPhys (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : f r = ((g r : ℂ) * S r).re := by
    have hLocal : deriv (Canonical.FlatCone.profile c modes z U j) r =
        deriv (fun r => tensorMaster j.degree w r) r := by
      apply EventuallyEq.deriv_eq
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact tensorProfile_eq_master c I hz hU j hj ht
    unfold f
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
  rw [← lowerAll_pair_memLp j.degree hg.continuous hgLp hA hF hFLp hM]
  change (∫ r, (u r : ℂ) * freePacket w r).re = _
  rw [tensorPacket_pair_integral hw hwB hu.continuous hu.integrable hu₀ huB]
  have hPair :
      (∫ k : Space3, w k *
        ((Real.sqrt (2*Real.pi) : ℂ) * conj (transform1 u (2*‖k‖)))) =
      (c.hbar : ℂ) * Complex.I * conj (pairAmp z (modeAmp c I j g)) := by
    unfold pairAmp
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [stationFlat_modeAmp_cartesian c I j hg hc] with k hk
    rw [show modeAmp c I j g k = _ from hk]
    exact tensorWeight_pair c I z hj u k
  rw [hPair, mul_assoc, Complex.re_ofReal_mul]
  simp [Complex.mul_re]

/-- The exact flat profile pairs against any smooth compact test on the
positive ray by the marked mode amplitude at the original band. -/
theorem stationFlat_profile_flux (c : Constants) (I : Band) {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) (j : ModeIndex)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioi 0) :
    let f := fun r => deriv (Canonical.FlatCone.profile c modes z U j) r * g r
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), f r) = c.hbar * (pairAmp z (modeAmp c I j g)).im := by
  obtain ⟨J,hJ⟩ := stationFlatMode_band hc hs
  by_cases hj : j.type = .scalar
  · exact stationFlat_scalarFlux c I hz hU hj hg hc hJ
  · exact stationFlat_tensorFlux c I hz hU hj hg hc hJ

end QG.Scalar.Measurements.Area.Cone
