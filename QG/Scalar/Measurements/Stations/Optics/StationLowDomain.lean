import QG.Scalar.Measurements.Stations.Optics.StationLowFactors
import QG.Scalar.Measurements.Stations.Optics.StationLowReference
import QG.Scalar.Measurements.Stations.Optics.StationLowReferencePath
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRegistered
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms

/-! The signed joint chart and its low-mode values at the vacuum reference. -/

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

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

/-- Data shared by the two energy comparisons, chosen at fixed shape. -/
structure StationLowDomain (e : Canonical.Background x) (χ : Test) (τ a : ℝ) where
  ε : ℝ
  O : Set Param
  F : Param × QuotientPoint → QuotientPoint
  patch : StationOpticalDomain e χ τ ε O F
  near : O ∈ 𝓝[{p : Param | 0 < p.1}] (0,a)
  J : Param × QuotientPoint → QuotientPoint
  K : Param × ℝ → ℝ
  R : Param × QuotientPoint → ℝ
  clock : ContDiffAt ℝ ∞ K ((0,a),0)
  clock_zero : K ((0,a),0) = 0
  radius : ContDiffAt ℝ ∞ R ((0,a),0,0)
  radius_zero : R ((0,a),0,0) = 0
  slice : ∀ θ ∈ O, let z := seedLabel c χ θ
    let y := rimStrengthToAmplitude c θ
    ∃ A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z))
      (fun p => F (θ,p)),
      A.K = (fun s => K (y,s)) ∧ (∀ b p, A.raw b p = J (y,p.1+K (y,b),p.2)) ∧
        ∀ p, stationOpticalRadius e z (fun q => F (θ,q)) p = R (y,p)
  δ : ℝ
  factors : StationLowFactors e χ τ a δ J
  origin : let w := ((((0,a) : Param),(0:ℝ)),(0:ℝ))
    factors.F w = -1 ∧ factors.U w = -1 ∧ factors.W w = 2*a/5

/-- The actual signed development fixes the normalized dipole value
by its proper-time jets along the small positive diagonal path. -/
theorem stationLowDomain (e : Canonical.Background x) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hχ : Completion χ) (a : ℝ) (hτ : 0 < τ) :
    Nonempty (StationLowDomain e χ τ a) := by
  obtain ⟨ε,O,F,hD,hO,J,K,R,V,hV,h₀,hJ,hJ₀,hK,hK₀,hR,hR₀,hs⟩ :=
    stationOpticalJointRegistered G hFlow hLift χ a hτ
  obtain ⟨δ,⟨L⟩⟩ := stationLowFactors e G hFlow hLift hχ a τ hV h₀ hJ hJ₀
  refine ⟨⟨ε,O,F,hD,hO,J,K,R,hK,hK₀,hR,hR₀,hs,δ,L,?_⟩⟩
  obtain ⟨hk,ht,hy,hpath⟩ := stationLowReferencePath e G hFlow hLift hχ a hτ hD.width hO
    (hJ.continuousOn.continuousAt (hV.mem_nhds h₀)) hJ₀ hK.continuousAt hK₀ (by
      intro θ hθ z y
      obtain ⟨A,_,hraw,_⟩ := hs θ hθ
      exact ⟨_,A,hraw⟩)
  have hopen : IsOpen (stationLowRegion a δ) := isOpen_ball.prod isOpen_Ioo
  have hI : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr L.width,L.width⟩
  have hA : (((0,a),0),0) ∈ stationLowRegion a δ := ⟨mem_ball_self L.width,hI⟩
  have hc {g : (Param × ℝ) × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (stationLowRegion a δ)) :
      ∀ᶠ w in 𝓝 (((0,a),0),0), ContinuousAt g w :=
    (hopen.eventually_mem hA).mono fun _ h => hg.continuousOn.continuousAt (hopen.mem_nhds h)
  apply stationLowReference e G hFlow hLift hχ a τ hk ht (hc L.radial) (hc L.clock) (hc L.pivot)
  filter_upwards [hpath,hy.eventually (ball_mem_nhds _ L.width),
    self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs hball hs₀
  obtain ⟨P,htip,hq⟩ := hs
  refine ⟨P,htip,?_⟩
  have hS₀ : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hn : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (-δ) δ ∩ P.S :=
    nhdsWithin_le_nhds ((isOpen_Ioo.inter P.open_s).mem_nhds ⟨hI,hS₀⟩)
  filter_upwards [hn,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr hr₀
  let y := rimStrengthToAmplitude c (s,a)
  have hη : 0 < y.1 := Real.sqrt_pos.2 (div_pos hs₀ (mul_pos Real.pi_pos c.gravity))
  have hmem : ((y,0+K (y,s)),r) ∈ stationLowRegion a δ := by
    rw [zero_add]
    exact ⟨hball,hr.1⟩
  obtain ⟨h₁,h₂,h₃⟩ := L.read (θ := (s,a)) P rfl hη.ne' hq (0,r)
    ⟨P.zero_u,hr.2⟩ hmem (le_of_lt hr₀)
  simpa only [zero_add] using And.intro h₁ (And.intro h₂ (h₃ hr₀).2)

end QG.Scalar.Measurements.Stations
