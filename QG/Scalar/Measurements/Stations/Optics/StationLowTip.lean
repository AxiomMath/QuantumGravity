import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot
import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralJointLimit
import QG.Scalar.Measurements.NullFaces.Charts.SeedCentralDipoleJets
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointScalar

/-! The signed normalized central values of the low radial reads. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory PilotGrazingNewtonMargin PilotGrazingAmbient
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

open QG.Canonical.BH.FractionSymbol (radialPoint)
open private singletonLapse from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
open private centralProperJet_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedCentralLinear
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_dipolePivot_cut from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot

set_option maxHeartbeats 1600000

/-- The normalized low reads at the tip are determined by the proper-time scalar jets. -/
theorem stationLowTip {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e (seedLabel c χ θ) τ b) (hχ : Completion χ)
    {f u q : ℝ → ℝ} (hf : ContinuousAt f 0) (hu : ContinuousAt u 0) (hq : ContinuousAt q 0) :
    let y := rimStrengthToAmplitude c θ
    let η := y.1
    let F := fun a : ℝ × ℝ => seedIncoming_signedScalar e χ ((a.1,y.2),a.2,0)
    let v := fun a : ℝ × ℝ => -(seedIncoming_signedLapse e χ ((a.1,y.2),a.2,0))⁻¹
    let j := fun n => centralProperJet v F n (η,P.future) / η
    η ≠ 0 → ContDiffAt ℝ ∞ F (η,P.future) → ContDiffAt ℝ ∞ v (η,P.future) →
    (∀ᶠ r in 𝓝[>] (0:ℝ),
      radialSliceDeriv P.fields.φ (0,r) = η * f r ∧
      angularSliceDeriv P.fields.φ (0,r) = η * u r ∧
      seedMasterDipolePivot P (0,r) = r^5 * η^2 * q r) →
    f 0 = j 1 ∧ u 0 = j 1 ∧
    q 0 = -j 1 * j 3 / 15 + c.gamma * η^2 * (j 1)^4 / 30 + 4 * (j 2)^2 / 45 := by
  intro y η F v j hη hF hv hRead
  let hz := seedLabel_spec c χ θ
  let T (s : ℝ) := (P.q (s,0)).1
  let A (s : ℝ) := angularSliceDeriv P.fields.φ (s,0)
  let B (a : QuotientPoint) :=
    Canonical.waitScalar e [(seedLabel c χ θ,0)] 0 (a.1,radialPoint a.2)
  have hT₀ : T 0 = P.future := congrArg Prod.fst P.tip
  have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl, P.rim_pos.le⟩
  have hAxis (s : ℝ) (hs : s ∈ P.U) : P.q (s,0) = (T s,0) :=
    Prod.ext rfl (P.fields.vertex s hs).1
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ P.U := P.open_u.mem_nhds P.zero_u
  have hRight : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ P.S ∧ 0 < r := by
    have hInside : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ P.S :=
      nhdsWithin_le_nhds (P.open_s.mem_nhds hS₀)
    exact hInside.and self_mem_nhdsWithin
  have hLimit {a d : ℝ → ℝ} (ha : ContinuousAt a 0) (hd : ContinuousAt d 0)
      (he : a =ᶠ[𝓝[>] (0 : ℝ)] d) : a 0 = d 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left nhdsWithin_le_nhds)
      (hd.tendsto.mono_left nhdsWithin_le_nhds) he
  have hSpeed (s : ℝ) : v (η,T s) =
      -(singletonLapse e (seedLabel c χ θ) (T s,0))⁻¹ := by
    change -(seedIncoming_signedLapse e χ (rimStrengthToAmplitude c θ,T s,0))⁻¹ = _
    unfold seedIncoming_signedLapse singletonLapse
    rw [seedIncoming_signedAux_strength]
  have hClock : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt T (v (η,T s)) s := by
    filter_upwards [hNear] with s hs
    have h := (P.stationOpticalRaw hχ hz).2 s hs
    rw [hAxis s hs] at h
    rw [hSpeed s]
    exact h
  have hDate : Tendsto (fun s => (η,T s)) (𝓝 0) (𝓝 (η,P.future)) := by
    rw [← hT₀]
    exact (continuousAt_const.prodMk hClock.self_of_nhds.continuousAt).tendsto
  obtain ⟨_, _, _, hB, _⟩ := seedRaw_regularFields (e := e) hχ hz P.regular
  have hScalar : (fun s => P.fields.φ (s,0)) =ᶠ[𝓝 0] fun s => F (η,T s) := by
    filter_upwards [hNear] with s hs
    have hAt : (s,0) ∈ P.U ×ˢ P.S := ⟨hs,hS₀⟩
    have hNs := (P.open_u.prod P.open_s).mem_nhds hAt
    have hLine : Continuous (fun r : ℝ => (s,r)) := continuous_const.prodMk continuous_id
    have hΦ := (P.fields.smooth.2.2.continuousOn.continuousAt hNs).comp hLine.continuousAt
    have hq := (P.smooth.continuousOn.continuousAt hNs).comp hLine.continuousAt
    have hBC : ContinuousAt B (P.q (s,0)) :=
      hB.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨P.date (s,0) hAt,mem_univ _⟩)
    have hEq : (fun r => P.fields.φ (s,r)) =ᶠ[𝓝[>] (0 : ℝ)] fun r => B (P.q (s,r)) := by
      filter_upwards [hRight] with r hr
      exact ((P.fields.metric (s,r) ⟨hs,hr.1⟩ hr.2 (axis 0) (vacuum_axis_norm 0)).1).symm
    have hBQ : ContinuousAt (fun r : ℝ => B (P.q (s,r))) 0 :=
      hBC.comp (f := fun r : ℝ => P.q (s,r)) hq
    calc
      P.fields.φ (s,0) = B (P.q (s,0)) := hLimit hΦ hBQ hEq
      _ = B (T s,0) := congrArg B (hAxis s hs)
      _ = F (η,T s) := by
        change B (T s,0) = seedIncoming_signedScalar e χ (rimStrengthToAmplitude c θ,T s,0)
        rw [seedIncoming_signedScalar_strength]
  have hJets (n : ℕ) : iteratedDeriv n (fun s => F (η,T s)) =ᶠ[𝓝 0]
      fun s => centralProperJet v F n (η,T s) := by
    induction n with
    | zero => simp [centralProperJet]
    | succ n ih =>
      let J := centralProperJet v F n
      have hJ₁ : ContDiffAt ℝ 1 J (η,P.future) :=
        (centralProperJet_smooth hv hF n).of_le (by simp)
      rw [iteratedDeriv_succ]
      filter_upwards [ih.deriv, hDate.eventually (hJ₁.eventually (by simp)), hClock]
        with s hD hJ hTs
      rw [hD]
      have hd : DifferentiableAt ℝ (fun t => J (η,t)) (T s) :=
        hJ.differentiableAt_one.comp (T s) ((differentiableAt_const η).prodMk differentiableAt_id)
      change deriv ((fun t => J (η,t)) ∘ T) s = v (η,T s) * deriv (fun t => J (η,t)) (T s)
      rw [(hd.hasDerivAt.comp s hTs).deriv, mul_comm]
  have hA₁ : A =ᶠ[𝓝 0] iteratedDeriv 1 (fun s => F (η,T s)) := by
    simpa only [A, angularSliceDeriv, iteratedDeriv_succ, iteratedDeriv_zero] using hScalar.deriv
  have hA₂ : deriv A =ᶠ[𝓝 0] iteratedDeriv 2 (fun s => F (η,T s)) := by
    rw [iteratedDeriv_succ]
    exact hA₁.deriv
  have hA₃ : deriv (deriv A) =ᶠ[𝓝 0] iteratedDeriv 3 (fun s => F (η,T s)) := by
    rw [iteratedDeriv_succ]
    exact hA₂.deriv
  have hJet₁ : A 0 = centralProperJet v F 1 (η,P.future) := by
    simpa only [hT₀] using (hA₁.trans (hJets 1)).eq_of_nhds
  have hJet₂ : deriv A 0 = centralProperJet v F 2 (η,P.future) := by
    simpa only [hT₀] using (hA₂.trans (hJets 2)).eq_of_nhds
  have hJet₃ : deriv (deriv A) 0 = centralProperJet v F 3 (η,P.future) := by
    simpa only [hT₀] using (hA₃.trans (hJets 3)).eq_of_nhds
  obtain ⟨hAngular, hRadial⟩ :=
    seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hAt := (P.open_u.prod P.open_s).mem_nhds
    (show (0,0) ∈ P.U ×ˢ P.S from ⟨P.zero_u,hS₀⟩)
  have hLine : Continuous (fun r : ℝ => ((0 : ℝ),r)) := continuous_const.prodMk continuous_id
  have hF₀ : radialSliceDeriv P.fields.φ (0,0) = η * f 0 :=
    hLimit ((hRadial.continuousOn.continuousAt hAt).comp hLine.continuousAt)
      (continuousAt_const.mul hf) (hRead.mono fun _ h => h.1)
  have hU₀ : angularSliceDeriv P.fields.φ (0,0) = η * u 0 :=
    hLimit ((hAngular.continuousOn.continuousAt hAt).comp hLine.continuousAt)
      (continuousAt_const.mul hu) (hRead.mono fun _ h => h.2.1)
  have hVertex := (P.vertexScalarJet hχ hz P.zero_u).1
  refine ⟨(eq_div_iff hη).2 ?_, (eq_div_iff hη).2 ?_, ?_⟩
  · exact (mul_comm _ _).trans (hF₀.symm.trans (hVertex.trans hJet₁))
  · exact (mul_comm _ _).trans (hU₀.symm.trans hJet₁)
  have hEq : (fun r => η^2 * q r) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r => Canonical.Null.lowW (P.realize hχ hz) r / r^5 := by
    filter_upwards [hRead,hRight] with r h hr
    rw [← seedMaster_dipolePivot_cut P hχ hz, h.2.2]
    exact (eq_div_iff (pow_ne_zero 5 hr.2.ne')).2 (by ring)
  have hLim := tendsto_nhds_unique_of_eventuallyEq
    ((continuousAt_const.mul hq).tendsto.mono_left nhdsWithin_le_nhds)
    (P.realize_dipole_tip_limit hχ hz) hEq
  change η^2 * q 0 = -A 0 * deriv (deriv A) 0 / 15 + c.gamma * (A 0)^4 / 30 +
    4 * (deriv A 0)^2 / 45 at hLim
  rw [hJet₁,hJet₂,hJet₃] at hLim
  apply mul_left_cancel₀ (pow_ne_zero 2 hη)
  rw [hLim]
  dsimp only [j]
  field_simp [hη]

end QG.Scalar.Measurements.Stations
