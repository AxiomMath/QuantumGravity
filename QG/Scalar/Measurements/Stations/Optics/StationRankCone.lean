import QG.Scalar.Measurements.Stations.Optics.StationLowRank
import QG.Scalar.Measurements.Stations.Optics.StationLowSmall
import QG.Scalar.Measurements.Stations.Optics.StationMarkedCone
import QG.Scalar.Measurements.Stations.Optics.StationOpticalBox

/-! Wide cones of full low rank realizing the original Ward tests. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {a τ b δ : ℝ} {J : Param × QuotientPoint → QuotientPoint}

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

variable {hχ : Completion χ} {p θ : Param}

/-- The signed chart, the low rank certificate and the physical density
are retained on one and the same realization. -/
structure StationRankCone (D : StationLowDomain e χ τ a) (B : SeedBox e hχ b τ p)
    (θ : Param) (u v : QuotientPoint → ℝ) (T : Amp → FaceAffineL2 (B.D θ).B) where
  P : SeedDiamondRawInputs e (B.z θ) τ b
  hz : Seed c χ θ (B.z θ)
  X : ℝ → ℝ
  L : SeedMasterLowChart P
  raw : let y := rimStrengthToAmplitude c θ
    ∀ q, P.q q = D.J (y,q.1+D.K (y,b),q.2)
  chart : StationProbeChart P b 0 (D.bondi θ b) u v
  inside : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 ≤ q.2 →
    D.bondi θ b q ∈ L.U ×ˢ L.I
  strict : Strict (P.realize hχ hz) B.C true
  clock : EqOn (B.D θ).affine (P.realize hχ hz).affine (Icc 0 (B.D θ).rim)
  cone : StationWaveCone 0 b (P.realize hχ hz).B X u v
  cap : let E := P.realize hχ hz
    ∀ s ∈ Ioo 0 E.B, X s ∈ Ioo 0 b ∧ ∃ r ∈ Ioo 0 E.rim,
      E.affine r = s ∧ D.bondi θ b (b-X s,X s) = (0,r)
  endpoint : (B.D θ).B = (P.realize hχ hz).B
  U : Amp → FaceAffineL2 (P.realize hχ hz).B
  density : HEq T U
  ward : FlightWardRead P hχ hz U
  energy : ∀ (I : Band) (M : ℝ),
    FlightConeEnergy c I M (P.realize hχ hz).regular.2.2.2.2.2.2.1 U ↔
      FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 T

/-- Every member of a sufficiently small registered box has a full cone
with one joint pair of smooth conformal coefficients for the whole box. -/
theorem StationLowDomain.cones (D : StationLowDomain e χ τ a) (ha : 0 < a) :
    ∃ α > (0:ℝ), ∀ b ∈ Ioo 0 α, ∀ {p : Param} (B : SeedBox e hχ b τ p),
      (∀ θ ∈ closedBall p B.r, θ ∈ D.O ∧ 0 < θ.1 ∧
        rimStrengthToAmplitude c θ ∈ ball ((0,a) : Param) α) →
      let V := (D.O ∩ B.V) ×ˢ stationOpticalSquare D.ε
      ∃ u v : Param × QuotientPoint → ℝ,
        ContDiffOn ℝ ∞ u V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ w ∈ V, 0 < 1+w.2.2^2*u w) ∧
        2*b < D.ε ∧ ∀ θ ∈ closedBall p B.r, ∀ T : Amp → FaceAffineL2 (B.D θ).B,
          FlightWardOn (B.D θ) hχ θ τ T →
          Nonempty (StationRankCone D B θ (fun q => u (θ,q)) (fun q => v (θ,q)) T) := by
  obtain ⟨ρ,hρ,hR⟩ := D.rank ha
  obtain ⟨α,hα,hε,hαρ,hsmall⟩ := stationLowSmall (half_pos D.patch.width) hρ
    D.clock.continuousAt D.clock_zero D.radius.continuousAt D.radius_zero
  refine ⟨α,hα,?_⟩
  intro b hb p B hB V
  have hbε : 2*b < D.ε := by linarith only [hb.2,hε]
  obtain ⟨u,v,hu,hv,hpos,heq⟩ := D.patch.coefficients B
  refine ⟨u,v,hu,hv,hpos,hbε,?_⟩
  intro θ hθ T hT
  obtain ⟨ho,hs,hy⟩ := hB θ hθ
  let y := rimStrengthToAmplitude c θ
  have hη : 0 < y.1 := Real.sqrt_pos.2 (div_pos hs (mul_pos Real.pi_pos c.gravity))
  have hmem : θ ∈ D.O ∩ B.V := ⟨ho,B.covers hθ⟩
  have hsub : MapsTo (fun q : QuotientPoint => (θ,q)) (stationOpticalSquare D.ε) V :=
    fun _ h => ⟨hmem,h⟩
  have hj : ContDiffOn ℝ ∞ (fun q : QuotientPoint => (θ,q)) (stationOpticalSquare D.ε) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hlabel := B.label θ hmem.2
  have hs' := D.slice θ ho
  rw [← hlabel] at hs'
  obtain ⟨A,hK,hJ,hRadius⟩ := hs'
  obtain ⟨P,hz,X,hq,chart,hrim,strict,clock,cone,cut,hEnd,U,hU,read,energy⟩ :=
    B.markedCone hθ hbε A (hu.comp hj hsub) (hv.comp hj hsub) (heq θ hmem) hT
  have hRaw (q : QuotientPoint) : P.q q = D.J (y,q.1+D.K (y,b),q.2) :=
    (congrFun hq q).trans (hJ b q)
  have hBondi : (fun q : QuotientPoint => (A.K (q.1+q.2)-A.K b,
      stationOpticalRadius e (B.z θ) (fun q => D.F (θ,q)) q)) = D.bondi θ b := by
    funext q
    rw [hK,hRadius]
    rfl
  rw [hBondi] at chart hrim cut
  obtain ⟨L,hL⟩ := D.cover ha hR hlabel P chart hrim hη.ne' (ball_subset_ball hαρ.le hy)
    hRaw (hsmall y hy b hb)
  exact ⟨⟨P,hz,X,L,hRaw,chart,hL,strict,clock,cone,cut,hEnd,U,hU,read,energy⟩⟩

end QG.Scalar.Measurements.Stations
