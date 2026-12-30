import QG.Scalar.Measurements.Stations.Waves.StationCommonColumns
import QG.Scalar.Measurements.Stations.Pulses.StationLaunchArrayOn
import QG.Scalar.Measurements.Stations.Waves.StationWaveCover
import QG.Scalar.Measurements.Stations.Waves.StationWaveSmoothCongr
import QG.Scalar.Measurements.Stations.Waves.StationWaveTemporal

/-! Use one time cutoff, one physical column family and one frame for both arrays and every tile. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical.Null Canonical.Stations Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {w : Field x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param} {S : History → Tangent}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- One time harmonic test on smooth inputs in 0 < r < b. Only the
prices precede the member. The leading slice and Ward representative
may be selected separately for each member. -/
def StationTemporalEstimate (B : SeedBox e hχ b τ p) (Q : Param × QuotientPoint → QuotientPoint)
    (l : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (K : ℝ), ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ θ ∈ closedBall p B.r,
    ∃ (D : ℝ) (Y : FrameOp) (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      FlightFrameSlice B θ D Y ∧
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W ∧
      StationWaveBoundsOn c b l b W (fun z => ψ z.1) Y n K M δ

/-- The early switch supplies the graph estimates inside the longer period.
The same corrected frame and probes also synthesize all compact launches.
Both choices precede the grid bounds, the scale and the physical menu. -/
theorem StationPhysicalProbes.temporalMenus
    {U : Optical.Annulus e hχ τ} {hτ : 0 < τ}
    {A : StationOpticalPair B (2*b) ε cap O Q} {f₀ : StationCellBasis 55} {y : ℝ}
    {T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
      (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r}
    {I : Band} {patch : StationCellPatch b y B.r I} {C : ℝ}
    {V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C}
    {V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C}
    (h : StationPhysicalProbes w S U hτ A T patch V V₁)
    {F : EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hVary : cap ≤ stationVaryCap hF hS hτ) (hSph : cap ≤ stationSphericalCap e hτ)
    (hMatch : U.Z.optical B I Q) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo 0 b ∧
      (∃ l ∈ Ioo 0 b, ∃ ψ, StationTimeCutoff J l ψ) ∧
      ∀ l ∈ Ioo 0 b, ∀ ψ, StationTimeCutoff J l ψ →
      ∃ D₀ ≥ (0:ℝ), ∃ Y : P.box → FrameOp, (∀ θ, FlightFrameSlice B θ.val D₀ (Y θ)) ∧
      ∃ W : P.box → Label → ModeIndex → QuotientPoint → ℝ,
        (∀ θ, ∃ u v, StationWaveWard (2*b) (-b) u v (W θ) ∧
          StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun s => Q (θ.val,s)) u v (W θ)) ∧
        (StationTemporalEstimate B Q l ψ →
          ∀ {ρ D : ℝ}, 0 < ρ → 0 < D → StationLaunchMenus w S P f ρ D) := by
  intro P f
  obtain ⟨read,outer,_,choice⟩ := h
  obtain ⟨d,hd,r,hr,he,R₀,hR₀,g,_,hg,hc,hs,hOne,_,_,u,v,W,_,hu,hv,chart,_⟩ :=
    choice zero_lt_one zero_lt_one
  obtain ⟨J,hJ,hJb,existsCut,d₀,hd₀,d₁,hLate,ζ,hζ,hζs,hζb,cover⟩ :=
    stationWaveSeparatedWindow hr hd he hR₀ hc hs
  refine ⟨J,hJ,hJb,existsCut,?_⟩
  intro l hl ψ hψ
  obtain ⟨hdl,hd₁,hw,hSwitch,hTile⟩ := cover l hl ψ hψ
  let χ₀ := fun z : QuotientPoint => ψ z.1 * ζ z.2
  have hl₀ := hl.1
  have hV (θ hθ) := (read θ hθ).2.2.1
  have hV₁ (θ hθ) := (outer θ hθ).1
  obtain ⟨D₀,hD₀,Y,hY,columns⟩ := A.commonColumns hτ F.base hLift hRadius
    V V₁ hV hV₁ hl₀ hl.2 hw W
  refine ⟨D₀,hD₀,Y,hY,W,fun θ =>
    ⟨_,_,(chart θ).2.1,(chart θ).2.2.1⟩,?_⟩
  rintro ⟨n,K,M,hM,δ,hδ,test⟩
  have smooth (θ : P.box) : StationWaveSmoothBounds c b l (W θ) χ₀ (Y θ) n K M δ := by
    obtain ⟨_,_,_,_,_,slice,ward,bound⟩ := test θ.val θ.property
    exact (bound.temporal hζ hζs hζb hM).congr (A := A) θ.property ward (chart θ).2.2.1
      hw slice (hY θ)
  obtain ⟨R,hR,L,hL,frames⟩ := columns hM smooth
  have odd (θ : P.box) : StationOddReading (V θ.val θ.property) I
      (stationWaveFace b (U.Z.conformal c.G b θ.val) (W θ)) := by
    rw [← (chart θ).2.2.2.1]
    exact (chart θ).2.2.2.2.1
  choose probes hTrace hPath using fun θ : P.box =>
    (chart θ).2.1.probes A.lengths.1.le (neg_nonpos.mpr B.spans.1.le) (hl.2.trans A.lengths.1)
      hw (U.Z.conformal c.G b θ.val) I hSwitch
  choose Y₁ Z hFrame hOff hSign hTest using fun θ : P.box =>
    frames θ (chart θ).2.1 (chart θ).2.2.1 (probes θ) (hPath θ)
  intro ρ D hρ hD
  refine ⟨?_,?_,?_⟩
  · refine A.physicalMenus hF hS hLift hRadius hτ hVary T patch V (r₀ := r) hR₀ hu hv W
      (fun θ => ⟨(chart θ).1,(chart θ).2.1,(chart θ).2.2.1,odd θ,(chart θ).2.2.2.2.2.2⟩) ?_
    obtain ⟨m,hm,w₀,hw₀,j,Z₀,a,ha,q,hq,E,hE,K₁,hK₁,H,hH,ξ,η,hPos,hξ,hη,G,hG,arrays⟩ :=
      B.station_graphs_on hτ A.time V patch T U.analytic hρ hD hd hdl.le hl₀ hg hc hs hOne
        hR₀ hR hM hL.le hδ
    refine ⟨m,hm,w₀,hw₀,j,Z₀,a,ha,q,hq,E,hE,K₁,hK₁,H,hH,ξ,η,hPos,hξ,hη,G,hG,?_⟩
    filter_upwards [arrays] with N rows
    intro k hk hk'
    obtain ⟨menu,array,graph⟩ := rows k hk hk'
    refine ⟨menu,array,?_,fun θ => (graph θ).1⟩
    intro θ
    refine (graph θ).2 (chart θ).1 he (probes θ) (Y₁ θ) (Z θ)
      (hFrame θ) (hOff θ) (hSign θ) (hTest θ) ?_
    rw [hTrace θ]
    exact odd θ
  · intro N k menu a v₀ E array L₀ C₀ plan r₁ i
    refine array.leaves ?_ plan r₁ i
    intro θ J hJ hMid s
    have tile := (patch.pair T f₀ θ.property hJ hMid (B := 7*b/8+1)
      (lt_add_of_pos_right _ zero_lt_one)).1 s
    exact ⟨tile.1,tile.2.1⟩
  · refine A.launchArrayOn hτ hSph V V₁ hV hV₁ T U.analytic patch hMatch hR₀ hl₀ hl.2
      hd₀ (d₁ := d₁) ⟨hLate,hd₁⟩ (g := g) hw hTile hR hM hδ ?_
    intro θ X
    exact ⟨_,_,W θ,(chart θ).1,(chart θ).2.1,(chart θ).2.2.1,odd θ,
      probes θ,Y₁ θ,Z θ,hPath θ,hFrame θ,hOff θ,hTest θ⟩

end QG.Scalar.Measurements.Stations
