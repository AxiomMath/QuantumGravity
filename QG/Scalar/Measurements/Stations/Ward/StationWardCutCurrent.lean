import QG.Scalar.Measurements.Stations.Ward.StationWardCurrentLimit
import QG.Scalar.Measurements.Stations.Ward.StationWardBaire
import QG.Scalar.Measurements.Stations.Ward.StationWardCharts
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! Pass the actual signed current to regular zero-rim cuts using only
the classical chart, compact-source density and smooth displacements. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

private theorem stationWardSourceCurrent {z : Label} {θ : Param}
    {D : Diamond e b z} {H : Amp → FaceAffineL2 D.B}
    (hH : FlightWardOn D hχ θ τ H)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (size : xNorm 6 (energyData c z) < δ)
    (reg : Canonical.Regular e (stripHistory z τ)) {M : ℝ} (strict : Strict D M true)
    (cert : FacePolarCertified D) (control : StationConeControl D)
    (equator : StationEquatorFamily D)
    {d : ℝ} {T : Amp → FaceAffineL2 d} (hd : 0 < d) (length : D.B = d) (same : HEq H T)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex} {L : ℝ}
    (X : Label → StationCutList b S P) (G : StationCutList b S P → Profile)
    (chart : ∀ s, StationCauchyTest true s → ∃ hG : energyDomain true d (G s),
      ‖faceEnergy hG‖ ≤ L * ‖s‖ ∧ ∀ w : Label, Annular (amplitude c.hbar w) →
        (X w).form s = -2 * ⟪facePosition hd hG,T (amplitude c.hbar w)⟫_ℝ)
    (form : ∀ s, StationCauchyTest true s → ∀ v, StationCauchyTest true v →
      s.form v = -faceSigma d (G s) (G v))
    {s v : StationCutList b S P}
    (hs : s ∈ closure {q | StationCauchyTest true q})
    (hv : v ∈ closure {q | StationCauchyTest true q})
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (sg : SmoothEnergy g)
    (read : ∀ w : Label, Annular (amplitude c.hbar w) →
      (X w).form s = -2 * (pairAmp (amplitude c.hbar w) f).im ∧
      (X w).form v = -2 * (pairAmp (amplitude c.hbar w) g).im) :
    s.form v = -2 * (pairAmp f g).im := by
  subst d
  cases eq_of_heq same
  rcases hH with ⟨Q,hz,rfl,ward⟩
  obtain ⟨W,V,_,hV,dense⟩ := stationMaster_density Q hχ hz strict (by simp) cert control equator
  have master (J : StationCompactSource (Q.realize hχ hz)) :
      ∃ U : SeedMasterMove Q hχ hz (W.A J.slab-W.R J.slab), W.read modes J.val = U.read modes :=
    ⟨V J,hV J modes⟩
  obtain ⟨j,K,hK,price⟩ := stationWardBaire Q hχ hz E hLift hRadius reg hδ htime size
    strict cert control W master
  have pair := stationWardPair Q hχ hz reg strict cert control W master H ward
  have skew := stationIncident_pairing Q hχ hz strict (by simp) cert control W
  refine stationWardCurrentLimit hd hK (W.read_energy modes) W.incident_valid
    (stationWardIncidentSmooth W) ?_ ?_ H pair price X G chart form hs hv hf hg sg read
  · intro F hF ε hε
    obtain ⟨J,hJ,he⟩ := dense modes F hF ε hε
    exact ⟨⟨J,hJ⟩,he⟩
  · intro i k
    apply mul_left_cancel₀ c.quantum.ne'
    rw [← mul_assoc,mul_comm c.hbar]
    exact skew i k

/-- A finite pair of cut responses with the two prescribed annular
readings has exactly the incident symplectic form. -/
theorem StationRankBox.wardCurrent (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (A : StationProbeBox B δ) (hH : FlightWardOn (B.D θ) hχ θ τ H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {s v : StationCutList b S P}
    (hs : s ∈ closure {q | StationCauchyTest true q})
    (hv : v ∈ closure {q | StationCauchyTest true q})
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (sg : SmoothEnergy g)
    (read : ∀ u, Annular u → ∃ X : StationCutList b S P, C.CutRead u X ∧
      X.form s = -2 * (pairAmp u f).im ∧ X.form v = -2 * (pairAmp u g).im) :
    s.form v = -2 * (pairAmp f g).im := by
  classical
  choose! X hX hRead using read
  obtain ⟨G,chart,form⟩ := R.wardCharts hθ C hK bound S P ho
  refine stationWardSourceCurrent hH E hLift hRadius hδ htime (A.size θ hθ)
    (A.strip θ hθ) (B.strict.2 θ hθ) (B.certified θ (B.covers hθ)) (A.control θ hθ)
    (A.family θ hθ).toStationEquatorFamily C.cone.length C.endpoint C.density
    (L := Real.sqrt K) (fun w => X (amplitude c.hbar w)) G ?_ form hs hv hf hg sg
    (fun _ hw => hRead _ hw)
  intro q hq
  obtain ⟨hG,size,h⟩ := chart q hq
  exact ⟨hG,size,fun _ hw => h _ _ (hX _ hw)⟩

end QG.Scalar.Measurements.Stations
