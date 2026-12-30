import QG.Scalar.Measurements.Stations.Optics.StationLowTip

/-! The low-mode factors at zero strength in the common optical clock. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory PilotGrazingNewtonMargin PilotGrazingAmbient
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

set_option maxHeartbeats 1600000

/-- The eventual original-field reads fix the three continuous normalized values at the reference. -/
theorem stationLowReference {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (a τ : ℝ)
    {K T : ℝ → ℝ} (hK : Tendsto K (𝓝[>] 0) (𝓝 0)) (hT : Tendsto T (𝓝[>] 0) (𝓝 0))
    {F U Q : (Param × ℝ) × ℝ → ℝ}
    (hF : ∀ᶠ w in 𝓝 (((0,a),0),0), ContinuousAt F w)
    (hU : ∀ᶠ w in 𝓝 (((0,a),0),0), ContinuousAt U w)
    (hQ : ∀ᶠ w in 𝓝 (((0,a),0),0), ContinuousAt Q w) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), let y := rimStrengthToAmplitude c (s,a)
      let p := (y,K s)
      ∃ P : SeedDiamondRawInputs e (seedLabel c χ (s,a)) τ s, P.future = T s ∧
        ∀ᶠ r in 𝓝[>] (0:ℝ),
          radialSliceDeriv P.fields.φ (0,r) = y.1 * F (p,r) ∧
          angularSliceDeriv P.fields.φ (0,r) = y.1 * U (p,r) ∧
          seedMasterDipolePivot P (0,r) = r^5 * y.1^2 * Q (p,r)) →
    F (((0,a),0),0) = -1 ∧ U (((0,a),0),0) = -1 ∧ Q (((0,a),0),0) = 2*a/5 := by
  intro hReads
  let l := 𝓝[>] (0 : ℝ)
  let y (s : ℝ) := rimStrengthToAmplitude c (s,a)
  let p (s : ℝ) := (y s,K s)
  let axis (s : ℝ) := ((y s).1,T s)
  let core : (Param × ℝ) × ℝ := (((0,a),0),0)
  let Sφ (w : ℝ × ℝ) := seedIncoming_signedScalar e χ ((w.1,a),w.2,0)
  let v (w : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((w.1,a),w.2,0))⁻¹
  let j (n : ℕ) (w : ℝ × ℝ) := centralProperJet v Sφ n w / w.1
  let coeff (w : ℝ × ℝ) := -j 1 w * j 3 w / 15 + c.gamma * w.1^2 * (j 1 w)^4 / 30 +
    4 * (j 2 w)^2 / 45
  have hPos (s : ℝ) (hs : 0 < s) : 0 < (y s).1 :=
    Real.sqrt_pos.2 (div_pos hs (mul_pos Real.pi_pos c.gravity))
  have hY : Tendsto y l (𝓝 ((0,a) : Param)) := by
    have hContinuous : Continuous y := by unfold y rimStrengthToAmplitude; fun_prop
    simpa [y, rimStrengthToAmplitude] using
      (hContinuous.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hPath : Tendsto (fun s => (p s,(0 : ℝ))) l (𝓝 core) :=
    (hY.prodMk_nhds hK).prodMk_nhds tendsto_const_nhds
  have hAxis : Tendsto axis l (𝓝[{w : ℝ × ℝ | 0 < w.1}] (0,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.continuousAt.tendsto.comp hY).prodMk_nhds hT, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    exact hPos s hs
  obtain ⟨D,hD,hD₀,hSmoothφ,hSmoothv⟩ :=
    seedIncoming_centralProperJet_regular e G hFlow hLift χ a
  have hAxisD : ∀ᶠ s in l, axis s ∈ D :=
    (hAxis.mono_right nhdsWithin_le_nhds).eventually (hD.mem_nhds hD₀)
  obtain ⟨hj₁,hj₂,hj₃⟩ := seedIncoming_centralProperJet_jointLimits e G hFlow hLift hχ a
  have hAmp : Tendsto (fun w : ℝ × ℝ => w.1)
      (𝓝[{w : ℝ × ℝ | 0 < w.1}] (0,0)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hCoeff : Tendsto coeff (𝓝[{w : ℝ × ℝ | 0 < w.1}] (0,0)) (𝓝 (2*a/5)) := by
    have h := ((hj₁.neg.mul hj₃).div tendsto_const_nhds (by norm_num : (15 : ℝ) ≠ 0)).add
        ((((tendsto_const_nhds (x := c.gamma)).mul (hAmp.pow 2)).mul (hj₁.pow 4)).div
          tendsto_const_nhds (by norm_num : (30 : ℝ) ≠ 0))
        |>.add (((tendsto_const_nhds (x := (4 : ℝ))).mul (hj₂.pow 2)).div
          tendsto_const_nhds (by norm_num : (45 : ℝ) ≠ 0))
    convert h using 2
    ring
  have hTrace : ∀ᶠ s in l,
      F (p s,0) = j 1 (axis s) ∧ U (p s,0) = j 1 (axis s) ∧ Q (p s,0) = coeff (axis s) := by
    filter_upwards [hReads, hAxisD, hPath.eventually hF, hPath.eventually hU, hPath.eventually hQ,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hsRead hsD hsF hsU hsQ hs
    obtain ⟨P,hDate,hRead⟩ := hsRead
    let η := (y s).1
    have hη : η ≠ 0 := (hPos s hs).ne'
    have hLine : ContinuousAt (fun r : ℝ => (p s,r)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have hAxisAt : (η,P.future) ∈ D := by rw [hDate]; exact hsD
    have hTips := stationLowTip P hχ (hsF.comp hLine) (hsU.comp hLine) (hsQ.comp hLine)
      hη (hSmoothφ.contDiffAt (hD.mem_nhds hAxisAt))
      (hSmoothv.contDiffAt (hD.mem_nhds hAxisAt)) hRead
    rw [hDate] at hTips
    exact hTips
  exact ⟨tendsto_nhds_unique (hF.self_of_nhds.tendsto.comp hPath)
      ((hj₁.comp hAxis).congr' (hTrace.mono fun _ hs => hs.1.symm)),
    tendsto_nhds_unique (hU.self_of_nhds.tendsto.comp hPath)
      ((hj₁.comp hAxis).congr' (hTrace.mono fun _ hs => hs.2.1.symm)),
    tendsto_nhds_unique (hQ.self_of_nhds.tendsto.comp hPath)
      ((hCoeff.comp hAxis).congr' (hTrace.mono fun _ hs => hs.2.2.symm))⟩

end QG.Scalar.Measurements.Stations
