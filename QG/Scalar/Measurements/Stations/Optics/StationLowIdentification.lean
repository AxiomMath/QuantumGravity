import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw
import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointScalar

/-! Identification of the registered low-mode coefficients in the translated optical chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Canonical.BH.FractionSymbol (radialPoint)
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open PilotGrazingAmbient PilotGrazingNewtonMargin

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonConformal singletonPsi singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

/-- The mixed metric coefficient and the scalar partials agree with their signed optical reads. -/
theorem stationLowIdentification {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e (seedLabel c χ θ) τ b) (hχ : Completion χ)
    {J : QuotientPoint → QuotientPoint} {σ : ℝ}
    {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2)
    (hq : P.q =ᶠ[𝓝 p] fun q => J (q.1+σ,q.2)) :
    let y := rimStrengthToAmplitude c θ
    let a := (p.1+σ,p.2)
    let f := fun q => seedIncoming_signedScalar e χ (y,J q)
    P.fields.k p = seedUpper_k (fun q => seedIncoming_signedPsi e χ (y,q))
      (fun q => seedIncoming_signedLapse e χ (y,q))
      (fun q => seedIncoming_signedShift e χ (y,q)) J a ∧
    radialSliceDeriv P.fields.φ p = radialSliceDeriv f a ∧
    angularSliceDeriv P.fields.φ p = angularSliceDeriv f a := by
  intro y a f
  let z := seedLabel c χ θ
  let ψ := singletonPsi e z
  let α := singletonLapse e z
  let β := singletonShift e z
  have hz : Seed c χ θ z := seedLabel_spec c χ θ
  have hPsi : (fun q : QuotientPoint => seedIncoming_signedPsi e χ (y,q)) = ψ := by
    funext q
    rcases q with ⟨t,r⟩
    unfold y ψ z seedIncoming_signedPsi seedIncoming_signedConformal singletonPsi singletonConformal
    rw [seedIncoming_signedAux_strength]
  have hLapse : (fun q : QuotientPoint => seedIncoming_signedLapse e χ (y,q)) = α := by
    funext q
    rcases q with ⟨t,r⟩
    unfold y α z seedIncoming_signedLapse singletonLapse
    rw [seedIncoming_signedAux_strength]
  have hShift : (fun q : QuotientPoint => seedIncoming_signedShift e χ (y,q)) = β := by
    funext q
    rcases q with ⟨t,r⟩
    unfold y β z seedIncoming_signedShift singletonShift
    rw [seedIncoming_signedAux_strength]
  have hChart : ∀ᶠ q in 𝓝 p, q ∈ P.U ×ˢ P.S := (P.open_u.prod P.open_s).mem_nhds hp
  have hDiff : DifferentiableAt ℝ P.q p :=
    (P.smooth.contDiffAt hChart).differentiableAt (by simp)
  obtain ⟨_, _, _, _, _, _, hPositive, hMetric, _, _⟩ := seedRaw_regularFields hχ hz P.regular
  have hAt : P.q p ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) := ⟨P.date p hp, mem_univ _⟩
  let n := axis (0 : Axis)
  have hn : ‖n‖ = 1 := by simp [n, axis]
  have hG := (hMetric (P.q p) hAt (P.fields.orientation p hp hr).1 n hn).1
  have hRadius : ψ (P.q p)^2 * (P.q p).2 = p.2 :=
    (P.stationOpticalRaw hχ hz).1 p hp hr.le
  obtain ⟨_, d, _, hLine⟩ := P.ray p hp
  have hRay : radialSliceDeriv (Prod.snd ∘ P.q) p =
      -seedUpper_speed ψ α β (P.q p) * radialSliceDeriv (Prod.fst ∘ P.q) p := by
    change deriv (fun r => (P.q (p.1,r)).2) p.2 =
      -seedUpper_speed ψ α β (P.q p) * deriv (fun r => (P.q (p.1,r)).1) p.2
    have hR : HasDerivAt (fun r => (P.q (p.1,r)).2)
        (seedUpper_speed ψ α β (P.q p) * d) p.2 := by
      simpa [ψ, α, β, z] using hLine.hasFDerivAt.snd.hasDerivAt
    have hT : HasDerivAt (fun r => (P.q (p.1,r)).1) (-d) p.2 := by
      simpa using hLine.hasFDerivAt.fst.hasDerivAt
    rw [hR.deriv, hT.deriv]
    ring
  have hCross := (P.fields.metric p hp hr n hn).2 (1,0) (0,1) 0 0
  have hPull := seedUpper_metricPullback hDiff (hPositive (P.q p) hAt).1.ne'
    hRadius hRay hn hG (1,0) (0,1) 0 0
  have hk : P.fields.k p = seedUpper_k ψ α β P.q p := by
    simpa using hCross.symm.trans hPull
  have hSlices {L M : QuotientPoint → ℝ}
      (h : L =ᶠ[𝓝 p] fun q => M (q.1+σ,q.2)) :
      radialSliceDeriv L p = radialSliceDeriv M a ∧
        angularSliceDeriv L p = angularSliceDeriv M a := by
    have hRad : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hAng : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
      (continuous_id.prodMk continuous_const).continuousAt
    refine ⟨(h.comp_tendsto hRad).deriv_eq, ?_⟩
    calc
      angularSliceDeriv L p = deriv (fun t => M (t+σ,p.2)) p.1 :=
        (h.comp_tendsto hAng).deriv_eq
      _ = angularSliceDeriv M a := deriv_comp_add_const (fun t : ℝ => M (t,p.2)) σ p.1
  have hTime := hSlices (L := Prod.fst ∘ P.q) (M := Prod.fst ∘ J)
    (hq.mono fun _ h => congrArg Prod.fst h)
  have hSpace := hSlices (L := Prod.snd ∘ P.q) (M := Prod.snd ∘ J)
    (hq.mono fun _ h => congrArg Prod.snd h)
  have hPosNear : ∀ᶠ q : QuotientPoint in 𝓝 p, 0 < q.2 :=
    (isOpen_Ioi.preimage continuous_snd).mem_nhds hr
  have hScalar : P.fields.φ =ᶠ[𝓝 p] fun q => f (q.1+σ,q.2) := by
    filter_upwards [hChart, hPosNear, hq] with q hqChart hqPos hqEq
    calc
      P.fields.φ q = Canonical.waitScalar e [(z,0)] 0 (radialMap P.q q n) :=
        (P.fields.metric q hqChart hqPos n hn).1.symm
      _ = seedIncoming_signedScalar e χ (y,P.q q) :=
        (seedIncoming_signedScalar_strength e χ θ (P.q q).1 (P.q q).2).symm
      _ = f (q.1+σ,q.2) := by
        simp only [f, hqEq]
  refine ⟨?_, hSlices hScalar⟩
  rw [hPsi, hLapse, hShift, hk]
  simp only [seedUpper_k, seedUpper_transverse, hTime.1, hTime.2, hSpace.2]
  rw [show P.q p = J a from hq.eq_of_nhds]

end QG.Scalar.Measurements.Stations
