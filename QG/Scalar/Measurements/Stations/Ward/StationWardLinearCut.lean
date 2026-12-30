import QG.Scalar.Measurements.Stations.Ward.StationWardCutLimit
import QG.Scalar.Measurements.Stations.Ward.StationWardCutCurrent

/-! All annular readings of a fixed zero-rim cut give a single
real-linear functional with a finite order at the current mark. -/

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

private theorem stationWardSourceLinear {z : Label} {θ : Param}
    {D : Diamond e b z} {H : Amp → FaceAffineL2 D.B}
    (hH : FlightWardOn D hχ θ τ H)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (size : xNorm 6 (energyData c z) < δ)
    (reg : Canonical.Regular e (stripHistory z τ)) {M : ℝ} (strict : Strict D M true)
    (cert : FacePolarCertified D) (control : StationConeControl D)
    (equator : StationEquatorFamily D)
    {d : ℝ} {T : Amp → FaceAffineL2 d} (hd : 0 < d) (length : D.B = d) (same : HEq H T) :
    ∃ j : ℕ, ∃ K ≥ (0:ℝ), ∀ {S : Finset ModeIndex} {P : Finset StationPolarIndex} {L : ℝ}
      (X : Amp → StationCutList b S P) (G : StationCutList b S P → Profile),
    (∀ z, StationCauchyTest true z → ∃ hG : energyDomain true d (G z),
      ‖faceEnergy hG‖ ≤ L * ‖z‖ ∧ ∀ f, Annular f →
        (X f).form z = -2 * ⟪facePosition hd hG,T f⟫_ℝ) →
    ∀ s ∈ closure {q | StationCauchyTest true q},
      (∀ f, Annular f → |(X f).form s| ≤ 2*K*L*‖s‖ * xNorm j (toEnergy c f)) ∧
      ∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
        (X (f + t • g)).form s = (X f).form s + t * (X g).form s := by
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
  refine ⟨j,K,hK,?_⟩
  intro S P L X G chart s hs
  refine stationWardCutLimit hd hK (W.read_energy modes) W.incident_valid ?_ H pair ?_
    X G chart hs
  · intro F hF ε hε
    obtain ⟨J,hJ,he⟩ := dense modes F hF ε hε
    exact ⟨⟨J,hJ⟩,he⟩
  · intro i f hf
    obtain ⟨w,hw,_⟩ := ward f hf
    rw [← hw]
    exact price i w

/-- The order precedes the angular lists and the loaded cuts. The
value on a cut is independent of all the auxiliary read choices. -/
theorem StationRankBox.wardLinear (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {M : ℝ} (hM : 1 ≤ M) (bound : C.CanonicalBound M)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (A : StationProbeBox B δ) (hH : FlightWardOn (B.D θ) hχ θ τ H) :
    ∃ j : ℕ, ∃ K ≥ (0:ℝ), ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ i ∈ S, i.type = .odd ∨ i.degree < 2) →
      ∀ s : StationCutList b S P, s ∈ closure {q | StationCauchyTest true q} →
      ∃ L : Amp → ℝ, (∀ f, Annular f → ∀ g, Annular g → ∀ t : ℝ,
        L (f + t • g) = L f + t * L g) ∧
        (∀ f, Annular f → |L f| ≤ K*‖s‖ * xNorm j (toEnergy c f)) ∧
        ∀ f, Annular f → ∀ X, C.CutRead f X → L f = X.form s := by
  classical
  obtain ⟨j,K,hK,limit⟩ := stationWardSourceLinear hH E hLift hRadius hδ htime
    (A.size θ hθ) (A.strip θ hθ) (B.strict.2 θ hθ) (B.certified θ (B.covers hθ))
    (A.control θ hθ) (A.family θ hθ).toStationEquatorFamily C.cone.length C.endpoint C.density
  refine ⟨j,2*K*Real.sqrt M,by positivity,?_⟩
  intro S P ho s hs
  have cuts (f : Amp) (hf : Annular f) : ∃ X : StationCutList b S P, C.CutRead f X := by
    obtain ⟨_,Y,read⟩ := C.cutReads f hf
    exact ⟨_,read S P⟩
  choose! X hX using cuts
  obtain ⟨G,chart,_⟩ := R.wardCharts hθ C hM bound S P ho
  obtain ⟨price,lin⟩ := limit (L := Real.sqrt M) X G (fun z hz =>
    let ⟨hG,hsize,read⟩ := chart z hz
    ⟨hG,hsize,fun f hf => read f _ (hX f hf)⟩) s hs
  refine ⟨fun f => (X f).form s,lin,price,?_⟩
  intro f hf Y hY
  have cont (Z : StationCutList b S P) : Continuous (fun q => Z.form q) :=
    (StationCutList.continuous_form b S P).comp (continuous_const.prodMk continuous_id)
  refine closure_minimal (s := {q | StationCauchyTest true q})
    (t := {q | (X f).form q = Y.form q}) ?_ (isClosed_eq (cont _) (cont _)) hs
  intro q hq
  obtain ⟨_,_,read⟩ := chart q hq
  exact (read f _ (hX f hf)).trans (read f Y hY).symm

end QG.Scalar.Measurements.Stations
