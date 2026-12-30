import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameLaunch
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMovingSeries

/-! A common pair of normalized frame launches and their projected signed hierarchy. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)
open scoped SchwartzMap InnerProductSpace Matrix

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- The frame and all launch prices precede the short interval, symbol
bounds and resolution. At each order the signed evolution starts from
the actual normalized launch expansion. Both real energy paths use
the very same frame and annular restriction. -/
theorem SeedPilotAnnulus.frameSeries (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (L : ℕ) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (R₀ : ℝ) (design : PilotSettings.Design)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) (small : Bool := false) :
    ∃ R ≥ R₀, 1 ≤ R ∧ ∃ D₀ ≥ (0:ℝ),
    (∀ θ ∈ closedBall center B.r, ∃ Y : FrameOp, FlightFrameSlice B θ D₀ Y ∧
      ∀ q : List (Factor), q.length ≤ L → (∀ d ∈ q, FlightFrameShift b M₀ d) →
        ∃ T : Tangent, FlightFrameAt b R Y q T) ∧
    ∃ M ≥ (1:ℝ), ∃ W ≥ (1:ℝ), ∃ A₀ ≥ (1:ℝ), ∃ n : ℕ → ℕ,
    ∃ Δ₀ ∈ Ioc 0 (min J.T τ), ∃ d > (0:ℝ), ∃ R' ≥ (1:ℝ), ∃ T' : ℕ → ℝ, (∀ j, 0 ≤ T' j) ∧
    ∀ Δ ∈ Ioc 0 Δ₀, ∀ r : ℕ, 16 ≤ r → ∀ {c' : ℝ}, 0 < c' →
    ∀ (order : ℕ → ℕ) (U : ℕ → ℝ), (∀ j, 0 ≤ U j) →
    ∃ K ≥ (1:ℝ), ∃ S : ℕ × ℕ → ℝ, (∀ j, 0 ≤ S j) ∧
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 Δ, ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
    b-‖y 0‖ = design.depth/N → ‖p 0‖ = 1 → 1-(⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = design.grazingSine^2/N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    let lam := (B.A θ).ψ (0,‖y 0‖)^4
    1 ≤ l ∧ ∃ z : Amp, SmoothEnergy z ∧ Amplitude z ∧ normAmp z = 1 ∧
      (∀ {Y : FrameOp}, FlightFrameSlice B θ D₀ Y →
        ∀ {q : List (Factor)}, q.length ≤ L → (∀ d ∈ q, FlightFrameShift b M₀ d) →
        ∀ {T : Tangent}, FlightFrameAt b R Y q T →
        FlightFrameAxis c T N l R M W ε lam z ∧
        FlightFrameAxis c T N l R M W ε lam (Complex.I • z) ∧
        let f := flightFrameSeed c T l z
        let h := flightFrameSeed c T l (Complex.I • z)
        |(pairAmp (toAmp c f) (toAmp c h)).im - 1| ≤ ε ∧
        ((∀ d ∈ q, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
          frameRep v.val =ᵐ[volume] facePastRotateAmp U (frameRep u.val) →
          frameRep (d.1 v).val =ᵐ[volume] facePastRotateAmp U (frameRep (d.1 u).val)) →
          PilotGrazingOddLaunch c f ∧ PilotGrazingOddLaunch c h) ∧
        ∀ {A : ℝ}, A₀ ≤ A → ∀ {Φ : EinsteinFlow c} {Z : Amp} {C t : ℝ},
          Φ.TangentInterval C Z t → t₀ ≤ t →
          PilotGrazingForcedPath Φ Z N b t₀ R A f (Φ.tangent Z f) 0 ∧
          PilotGrazingForcedPath Φ Z N b t₀ R A h (Φ.tangent Z h) 0) ∧
      ∃ (u : ℕ → Component → Poly) (f₀ : Component → 𝓢(Space3, ℂ))
        (Y P : ℝ → Space3) (F : ℝ → Phase → ℂ) (Z : ℝ → Mat),
      (∀ j, u j sc = 0) ∧
      (∀ a x, f₀ a x = pilotGrazingSeries l (y 0) (p 0) (Complex.I • (1 : Mat)) u (2*r) a x) ∧
      EqOn Y y (Icc 0 t₀) ∧ EqOn P p (Icc 0 t₀) ∧
      ScalarModel.Stations.ray (B.D θ).g (-Δ) Δ Y P ∧
      (∀ t ∈ Icc (-Δ) Δ, ‖Y t‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖P t‖ ∈ Ioo (1/4:ℝ) 4 ∧
        ∀ v ∈ ball (0:Phase) d, F t v =
          (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+v.1) (P t+v.2) : ℂ)) ∧
      Z 0 = Complex.I • 1 ∧
      ∀ G : ℝ → Component → Component → Phase → ℂ,
      (∀ a b i, ContinuousOn (fun t => iteratedFDeriv ℝ i (G t a b) 0) (Icc (-Δ) Δ)) →
      (∀ t ∈ Icc (-Δ) Δ, ∀ a b, PilotGrazingSymbolBounds l c' (2*r) 0 order U (G t a b)) →
      (∀ t ∈ Icc (-Δ) Δ, ∀ a, a ≠ sc → PilotGrazingCentralEntry small l (G t sc a 0)) →
      (∀ t ∈ Icc (-Δ) Δ, PilotGrazingSymbolBounds l c' (2*r) 2 order (T'+U) (F t) ∧
        (Z t)ᵀ = Z t ∧ (∀ i j, ‖Z t i j‖ ≤ R') ∧
        ∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x) ∧
      ∃ q m w, PilotGrazingSeriesEvolution l Δ K (n r) r S Y P F G Z z u f₀ q m w := by
  obtain ⟨R,hR₀,hR,D₀,hD₀,frames,cut,a,ha,hc,hAnn,_,A,_,_,_,n,H₀,hH₀,M,hM,W,hW,start⟩ :=
    flight_frame_grazing B hτ E hLift hRadius L hM₀ R₀ design κ hκ
  obtain ⟨A₀,hA₀,paths⟩ := pilotGrazingFramePath c B.spans.1 hR hM hW κ hκ
  obtain ⟨Δ₀,hΔ₀,d,hd,R',hR',T',hT',moving⟩ := J.movingSeries hτ V hI E hLift hRadius small
  refine ⟨R,hR₀,hR,D₀,hD₀,frames,M,hM,W,hW,A₀,hA₀,n,Δ₀,hΔ₀,d,hd,R',hR',T',hT',?_⟩
  intro Δ hΔ r hr c' hc' order U hU
  obtain ⟨K,hK,S,hS,solve⟩ := moving Δ hΔ (n r) r hr (hH₀ r 0) (hH₀ r 1) hc' order U hU
  refine ⟨K,hK,S,hS,?_⟩
  intro ε hε
  filter_upwards [start ε hε,eventually_gt_atTop (0:ℕ)] with N launch hN
  intro i hi θ hθ t₀ ht₀ y p ray depth unit sine strip l lam
  obtain ⟨hl,_,_,_,_,_,g,z,hg,_,_,hz,smooth,amp,norm,axis,all⟩ :=
    launch i hi (y 0) (p 0) depth unit sine
  obtain ⟨_,_,u,hsc,hu,f₀,hf₀,hErr⟩ := all r
  obtain ⟨Y,P,F,Z,hY,hP,hRay,chart,hZ,lower⟩ := solve θ hθ t₀ ht₀ y p ray strip
  refine ⟨hl,z,smooth,amp,norm,?_,u,f₀,Y,P,F,Z,hsc,hf₀,hY,hP,hRay,chart,hZ,
    lower hl z u f₀ hsc hu hf₀ (hErr 1)⟩
  intro X hX q hq shifts T hT
  obtain ⟨first,second,pair⟩ := axis hX hq shifts hT
  refine ⟨first,second,pair,?_,?_⟩
  · intro covariant
    have odd := pilotGrazingFrameLaunch hX shifts covariant hT cut a ha hc hAnn A l (y 0) (p 0)
      _ g z (fun i j x => (hg i j x).1) hz amp
    exact ⟨by simpa only [one_smul] using odd 1,odd Complex.I⟩
  · intro A' hA' Φ v C' t window ht
    exact ⟨paths hA' hN i hi hl first window ht,paths hA' hN i hi hl second window ht⟩

end QG.Scalar.Measurements.Stations
