import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPaths
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledEndpoint
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledPredictions
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledRank
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledRows
import QG.Scalar.Measurements.Survey.Rim.PilotAngularReturn
import QG.Scalar.Measurements.Stations.StationLaunchPilots

/-! Install and calibrate the four moving and two stationary arms on one grid. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical
open Canonical.Stations Canonical.PilotSettings Canonical.StationSources
open Boson.Labels
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotChordInverse Fields
open Barriers (modes)
open ScalarModel.Stations (frequency levels faceSlopes)
open scoped Classical InnerProductSpace Interval SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The smallness cap precedes the choice of box. For each positive
member the same launch is used in the paired force, both endpoint
projections and the derivative comparison. -/
theorem stationLaunchPilots (w : Field x) {F : Geometry.EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hτ : 0 < τ) (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ cap > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∃ ρ > (0:ℝ), cthickening ρ (closedBall p₀ B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
    ∀ J : SeedPilotAnnulus B, PilotGrazingPaths F J ρ →
    ∀ {K s : ℝ}, StationAngularTransport S P K → 1 ≤ K → 0 < s →
    (let f := fun θ => faceSlopes (P.D θ).g b
     ∀ v : Param, s*‖v‖ ≤ ‖fderiv ℝ f P.center v‖) →
    (let f := fun θ => faceSlopes (P.D θ).g b
     ∀ θ ∈ P.box, ‖fderiv ℝ f θ - fderiv ℝ f P.center‖ ≤ s/4) →
    ∀ {l D : ℝ}, 0 < l → l < D → StationLaunchPilots w S P J K l D := by
  obtain ⟨c₀,hc₀,calibrate⟩ := pilotScheduledCalibration w hF hLift hRadius hτ
  obtain ⟨c₁,hc₁,predict⟩ := pilotInstalledPredictions hF hτ
  obtain ⟨c₂,hc₂,rank⟩ := pilotInstalledRank F hτ
  refine ⟨min c₀ (min c₁ c₂),lt_min hc₀ (lt_min hc₁ hc₂),?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI P
  have hSmall θ hθ := (hSize θ hθ).trans_le (min_le_right ..)
  obtain ⟨ρ,hρ,hThick,atAnnulus⟩ :=
    rank (w := w) B (fun θ hθ => (hSmall θ hθ).trans_le (min_le_right ..)) hF V hI
  refine ⟨ρ,hρ,hThick,?_⟩
  intro J paths K₀ s transport hK₀ hs hSlope hNear l D₀ hl hD₀
  unfold StationLaunchPilots
  intro cut
  have hCut : cut.rOut < J.lo := half_lt_self J.posRadius
  obtain ⟨radius,hRadius₀,endpoints⟩ := J.installedEndpoint hLift hRadius hτ V hI cut
  obtain ⟨floor,carriers⟩ := paths
  obtain ⟨κ,M,hM,hκ,design⟩ := B.installedGrids (w := w) hτ V hI hF hLift hRadius J cut hCut
    sh sectors basis hx (by norm_num : (0:ℝ) < 1/32) (zero_lt_one.trans_le hRadius₀)
    zero_lt_one (by norm_num) hl hD₀ K₀ floor
  have hκ₁ i := (hκ i).2.1
  have hκ₀ i := zero_lt_one.trans_le (hκ₁ i)
  obtain ⟨R₀,_,Δ,hΔ,atTime⟩ := carriers κ (fun i => ⟨(hκ i).1,hκ₁ i⟩)
  obtain ⟨R,hR,hR₀,D,hDepth,hSine,_,_,_,hWidth,hSat,hMargin,
    a,ha,cost,Cgram,Agram,O,hO,err,hErr,hRapid,low,high,_,hLow,hHigh,
    t₁,ht₁,_,htP,_,grids⟩ := design R₀
  obtain ⟨t₂,ht₂,hT,hShort,rankAt⟩ := atAnnulus hLift hRadius J D hM hΔ
  obtain ⟨t₀,atLaunch,ht,ht'⟩ := (atTime.and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 t₁ from Ioc_mem_nhdsGT ht₁).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 t₂ from Ioc_mem_nhdsGT ht₂))).exists
  have htPrior : t₀ < P.time := ht.2.trans_lt htP
  have htJ := ht'.2.trans hT
  obtain ⟨μ,hμ,U,hU,rankCosts⟩ := rankAt t₀ ht' htPrior.le
  obtain ⟨H,hH,rankFor⟩ := rankCosts cost (zero_le_one.trans hR)
  obtain ⟨A,hA,pathsFor⟩ := atLaunch (ht'.2.trans_lt hShort) htJ
  obtain ⟨A',hA',predictions⟩ :=
    predict B (fun θ hθ => (hSmall θ hθ).trans_le (min_le_left ..)) V hI cost hA
  obtain ⟨ε₀,hε₀,ξ₀,hξ₀,rankEventually⟩ := rankFor hA hA'
  obtain ⟨q,X,hX,pathEventually⟩ := pathsFor ε₀ hε₀ ξ₀ hξ₀
  obtain ⟨C₁,hC₁,m,hm,calibration⟩ :=
    calibrate B (fun θ hθ => (hSize θ hθ).trans_le (min_le_left ..)) V I hI J D κ hκ₀
      hs hμ hU (zero_le_one.trans hH) hSlope hNear
  obtain ⟨C₂,hC₂,gridCap⟩ := grids t₀ ht
  refine ⟨D,κ,O,hO,hκ₀,cost,R,A',a,M,m,s/Real.pi,μ/Real.pi,zero_le_one.trans hR,
    zero_le_one.trans (hA.trans hA'),ha,hM,hm,div_pos hs Real.pi_pos,div_pos hμ Real.pi_pos,
    hSat,hMargin,max C₁ C₂,hC₁.trans (le_max_left ..),?_⟩
  intro C hC
  obtain ⟨hCal,hGrid⟩ := max_le_iff.mp hC
  have hRC := hC₂.trans hGrid
  have hc := zero_lt_one.trans_le (hR.trans hRC)
  obtain ⟨ε,_,hLimit,calEventually⟩ := calibration C hCal
  obtain ⟨ζ,hζ,hζRapid,bands⟩ :=
    transport.pilotBands (w := w) hK₀ (stationPilotDesign D O hO C) hc hErr hRapid
  refine ⟨ε,ζ,hLimit,hζ,hζRapid,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),gridCap C hGrid,calEventually,rankEventually,
      pathEventually,endpoints κ hκ₁ hX q] with N hN gridAt calAt rankN pathAt endpointAt
  let K := fun i => κ i * frequency N i
  obtain ⟨hCarrier,hRatio,dates,Z,hFinish,hReady,hBumps,atRim⟩ := gridAt
  let rim : P.box := ⟨p₀,mem_closedBall_self B.positive.1.le⟩
  obtain ⟨y,p,hRays,axes,hCompact,hAxes,atDisk⟩ := atRim rim
  obtain ⟨hle,wideBands⟩ := bands N
  refine ⟨t₀,htPrior,low,high,hLow,hHigh,dates,Z,hFinish,hReady,axes,hCompact,hAxes,?_⟩
  intro L hL disk
  obtain ⟨rimRows,grazingRows⟩ := atDisk L hL disk
  let Y (θ : P.box) := y θ disk
  let Q (θ : P.box) := p θ disk
  have ray (θ : P.box) := hRays θ disk
  have physical (i : Fin 6) (hi : 2 ≤ i.val) (θ : P.box) :=
    let data := ray θ
    pathAt i hi θ.val θ.property (Y θ) (Q θ) data.1
      (by simpa only [hDepth] using data.2.1) data.2.2.1
      (by simpa only [hSine,one_pow] using data.2.2.2.1)
      (by simpa only [hDepth,mul_one] using data.2.2.2.2)
  choose! f v force hPath hLocal hTrial using physical
  let Extra (i : Fin 6) (θ : P.box) (site : PilotSite w) :=
    let pulse := D.endBump N i
    let date := pilotChosenGrazingDate t₀ i
    let r := fun t => K i • Q θ t
    ∃ (E : Bool → BumpFrame w) (d width : ℝ) (band : Annulus),
      site = .grazing (Y θ) r pulse date E ∧
      (∀ side, ∃ (ι : Type) (G : ι → TT),
        PilotGrazingInstalledBank (cost i) N C L (K i) d (C*levels N i (K i))
          width (err N) (Y θ (date side)) (r (date side)) band (Z.bands i) G (E side) ∧
        (E side).coefficients = pilotGrazingFlightCoefficients S θ (E side) (K i) (f i θ)) ∧
      (∀ side t, t ∈ bumpDates pulse (date side) →
        ∃ a : Fin (E side).n → Bool → ℝ,
          normAmp (v i θ t - grazingEnergySynthesis (E side) (K i) a) ≤ A*pilotDecay N 6)
  have install (i : Fin 6) (hi : 2 ≤ i.val) (θ : P.box) (hθ : θ ∈ pilotGrid N rim) :
      ∃ row : PilotChosenGridArm w L dates Z disk (err N) i θ,
        (∀ β : P.box, dist β.val θ.val ≤ a/N → Flight P disk row.arm N C β row.site) ∧
        Extra i θ row.site ∧
        ∃ y p u date E, row.site = .grazing y p u date E ∧
          ∀ side j, (E side).q (K i) j ∈ axes ∧ (E side).p (K i) j ∈ axes := by
    have path := hPath i hi θ
    obtain ⟨row,E,hSite,hFly,hAxesE,hBanks⟩ :=
      grazingRows i hi θ hθ (f i θ) path.core.2 (path.amplitude.trans hR₀)
    refine ⟨row,hFly,?_,_,_,_,_,E,hSite,hAxesE⟩
    obtain ⟨hRay,_,hQ,hSin,hAnn⟩ := ray θ
    have endpoint := endpointAt ht.1 htJ θ.val θ.property (Y θ) (Q θ) hRay hQ
      (by simpa only [hSine,one_pow] using hSin)
      (fun t ht => ⟨(hAnn t ht).1,(hAnn t ht).2.1,(hAnn t ht).2.2.1⟩)
      dates i hi (hWidth i) (v i θ) (fun t ht =>
        ⟨path.smooth t (by simpa only [abs_of_pos ht.1] using ht.2),hLocal i hi θ t ht⟩)
    choose input bank coeff using hBanks
    refine ⟨E,_,_,_,hSite,fun side => ⟨_,(input side).tensor,bank side,coeff side⟩,?_⟩
    intro side t ht
    obtain ⟨a₀,hApprox⟩ := endpoint side (input side) (bank side) t ht
    exact ⟨a₀,hApprox.trans (le_mul_of_one_le_left (pilotDecay_pos hN _).le hA)⟩
  obtain ⟨rows,hRows⟩ := J.installedRows (A := dates) (Z := Z) S rim htPrior ha hN axes Extra
    rimRows install
  let wide := fun i u => (rows i u).widen hle
  let T := (pilotChosenPlanTable S rim wide htPrior (hζ N).le).plan
  obtain ⟨hRim,hGrazing,hSite₀,hExtra,hFly,hAxesT,hRimBound,hRimGeometry⟩ := hRows hle (hζ N).le
  obtain ⟨_,_,_,hBands⟩ := wideBands dates Z disk rim rows htPrior
  have hCarrier₁ (i) : 1 ≤ T.K i := (hCarrier i).1
  have hPred (l r) : T.predict (rightArm l) r = T.predict (leftArm l) r :=
    (pilotChosenPrediction S rim wide).predict_pair l r
  obtain ⟨packets,paired,rates⟩ :=
    predictions rim wide htPrior (hζ N).le hL hN hRC hle hCarrier₁ Y Q f v force hSite₀
      (fun i hi u => ⟨{ hPath i hi u.val with amplitude := (hPath i hi u.val).amplitude.trans hR₀ },
        hExtra i hi u⟩)
  have derivatives := rankN T hL hRC hc packets hCarrier₁ hRatio hBumps paired hPred Y Q f ray rates hTrial
  obtain ⟨cal,sec⟩ := calAt rim wide htPrior (hζ N).le (fun i => (hCarrier i).2)
    hFly paired (fun i r => (hBands i r).2.2.2.2) dates.ready_pos hRimGeometry
    (fun r _ => derivatives r)
  refine ⟨rim,wide,hRim,hGrazing,hAxesT,hRimBound,?_,packets,cal,sec⟩
  intro i hi r
  obtain ⟨_,_,_,y₀,p₁,hLo,hHi,_,rest⟩ := hRimGeometry r i hi
  exact ⟨y₀,p₁,hLo,hHi,rest⟩

end QG.Scalar.Measurements.Stations
