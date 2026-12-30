import QG.Scalar.Measurements.Stations.Pulses.StationLaunchArray

/-! Physical launches for every tile of a raw array with one prescribed window. -/

noncomputable section

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Canonical.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

theorem StationOpticalPair.launchArrayOn (A : StationOpticalPair B (2*b) ε cap O Q)
    (hτ : 0 < τ) (hc : cap ≤ stationSphericalCap e hτ) {C C₁ : ℝ}
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C₁)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (hV₁ : ∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ)))
    {Z : StationCellCore} {U : Set StationCellPoint} {y : ℝ}
    {n : ℕ} {F : StationCellBasis n} {I : Band}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F) U c.G b p y B.r)
    (h : Z.Analytic U) (patch : StationCellPatch b y B.r I) (hMatch : Z.optical B I Q)
    {r R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {l : ℝ} (hl : 0 < l) (hlb : l < b)
    {d₀ d₁ : ℝ} (hd₀ : d₀ ∈ Ioo 0 (b-r)) (hd₁ : d₁ ∈ Ioo (b-R₀⁻¹) l)
    {χ₀ : QuotientPoint → ℝ} {g : ℝ → ℝ}
    (hWindow : StationWaveWindow 0 l (2*b) χ₀)
    (hOne : ∀ z : QuotientPoint, z.1 ∈ Ioo d₀ d₁ → 0 ≤ z.2 → z.1+z.2 ≤ b → χ₀ z = 1)
    {R H δ : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (hδ : 0 < δ) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    (∀ θ : P.box, let X := Z.conformal c.G b θ.val
      ∃ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
        StationWaveChart Z (stationCellParam c.G b (θ.val,0,0)) I X b (-(2*b)) (-b) r R₀ u v ∧
        StationWaveWard (2*b) (-b) u v W ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun a => Q (θ.val,a)) u v W ∧
        StationOddReading (V θ.val θ.property) I (stationWaveFace b X W) ∧
        ∃ (L : StationWaveProbes I X b (-b) 0 l u v g) (D : Tangent) (K : StationWaveColumns),
          (∀ (w : Label) (m : ModeIndex), m.type = .odd → ∀ (t : ℝ),
            ⇑(L.path w m t) =ᵐ[(volume : Measure ℝ)] fun x => stationWaveLoad χ₀ (W w m) (t,x)) ∧
          StationWaveFrame b R D ∧ StationWaveOffTime b l H δ K ∧ L.tests c D hl K) →
    ∀ {N : ℕ} {k : Scale N} {M : StationOddMenu k P.disks} {d w E : ℝ},
      0 < N → ∀ A : StationPhysicalArray P f d w E M, ∀ ξ > (0:ℝ),
      ∃ g : P.box → A.slots.layout.Ports → Bool → Amp, ∀ θ i s,
        StationLaunchOrigin (P.D θ.val) (A.cell i.1.1) (M.test i.2.2 (i.1.2,i.2.1)) N (g θ i s) ∧
        Fields.FlightZeroMean (g θ i s) ∧ StationLaunchGraph c ξ (g θ i s)
          ((P.right θ.val θ.property).f (A.slots.rowSample θ i s)) := by
  intro P f hChart N k M d w E hN Y ξ hξ
  have hLaunch (θ : P.box) (i : Y.slots.layout.Ports) (s : Bool) :
      ∃ q : Amp,
        StationLaunchOrigin (P.D θ.val) (Y.cell i.1.1) (M.test i.2.2 (i.1.2,i.2.1)) N q ∧
        Fields.FlightZeroMean q ∧ StationLaunchGraph c ξ q
          ((P.right θ.val θ.property).f (Y.slots.rowSample θ i s)) := by
    have hAt := hChart θ
    obtain ⟨u,v,W,hCone,hWave,hWard,hRead,L,D,K,hPath,hFrame,hOff,hTests⟩ := hAt
    have hθ : θ.val ∈ closedBall p A.large.r := by rw [A.same]; exact θ.property
    have hComp := (Y.slots.rowShape θ i s).1.1
    rw [Y.raw θ] at hComp ⊢
    exact A.launchTileOn hτ hc θ.property (V θ.val θ.property) (V₁ θ.val hθ)
      (hV _ _) (hV₁ _ _) T h patch hMatch hR₀ hN (Y.inside i.1.1) (Y.midpoint i.1.1) s
      (M.supported i.2.2 (i.1.2,i.2.1)).1 hCone hWave hWard hRead hComp
      hl hlb hd₀.1 hd₀.2 hd₁.1 hd₁.2 L hWindow hOne hPath hR hH hδ hFrame hOff hTests ξ hξ

  choose q hOrigin hZero hGraph using hLaunch
  exact ⟨q,fun θ i s => ⟨hOrigin θ i s,hZero θ i s,hGraph θ i s⟩⟩

end QG.Scalar.Measurements.Stations
