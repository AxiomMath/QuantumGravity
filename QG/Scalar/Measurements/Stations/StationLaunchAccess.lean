import QG.Scalar.Measurements.Stations.StationLaunchTrial
import QG.Scalar.Measurements.Stations.Readout.StationMarkCalibration

/-! Marked access and the occupied trial on the same calibrated reader. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Classical Interval InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical Canonical.StationSources Canonical.StationFlags Canonical.Stations Fields
open ScalarModel.Stations (Record groupAt frequency)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}


/-- One launch tolerance and rapid error suffice for marked access and the occupied trial. -/
theorem stationLaunchAccess (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), 4*b < τ →
    ∀ {cap : ℝ} (A₀ : StationProbeBox B cap),
    cap ≤ d → cap ≤ stationSphericalCap e hτ → cap ≤ min e.small (e.time/τ) →
    StationFittedMarks w S B hτ →
    (∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) → FlightLines w S B D) →
    ∀ {entrancePrice : ℝ}, B.EntrancePrices w entrancePrice →
    ∀ {Cinv : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true Cinv)
      (read : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (design : PilotSettings.Design) (κ O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    BothFaces w S P → (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {K R R₁ a H m sR sG sat : ℝ},
    StationAngularTransport S P K → 1 ≤ K → 0 ≤ R → 0 ≤ R₁ → 0 < a →
    1 ≤ H → 0 ≤ m → 0 < sR → 0 < sG → (∀ t, |design.saturation t| ≤ sat) →
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ design.saturationRadius-1 →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {ρ γ M₀ G R₂ m₀ : ℝ},
    0 < ρ → 0 < γ → 1 ≤ M₀ → 0 < G → 0 ≤ R₂ → 1 ≤ m₀ →
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ hC : 1 ≤ C, ∀ {M : ℝ}, 0 < M →
    ∀ {η ζ : ℕ → ℝ}, (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    (∀ N, 0 < ζ N) → rapid atTop (fun N : ℕ => (N:ℝ)) ζ →
    ∀ {scale : ℕ → ℕ} (levels : ∀ l, Scale (scale l)), Tendsto scale atTop atTop →
    Tendsto (fun l => (levels l).s) atTop atTop →
    (∀ l, ((levels l).qubits : ℝ) ≤ C * (scale l:ℝ)^3) →
    ∃ δ : ℕ → ℝ, (∀ l, 0 ≤ δ l) ∧ rapid atTop (fun l => scale l) δ ∧
    ∀ᶠ l in atTop,
    let N := scale l
    let k := levels l
    ∀ (A : Slots P k) {C₅ : Encoder} (E : Code k C₅), FiveCode C₅ →
    k.level = n → ρ*N ≤ (k.rows:ℝ) → γ*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s →
    (A.layout.rows:ℝ) ≤ M₀*N → (k.cols:ℝ)*k.s ≤ M₀*(N:ℝ)^2 →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    let f := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) → (∀ β, stationBoundedAxesOn N b G (f β)) →
    StationVaryArray S P N R₂ h → StationVaryArray S P N R₂ f →
    ∀ {pilot : Set Amp},
    IsCompact (ampLp '' pilot) → (∀ f ∈ pilot, Amplitude f) →
    ∀ᶠ L in atTop, ∀ (hL : 0 < L), ∃ ξ > (0:ℝ), ∀ {pred : PilotPrediction w P N L C} (table : PilotPlanTable pred),
    (∀ i : Fin 6, i.val < 2 → ∀ u : ↥pred.grid, ∀ β : P.box,
      Flight P table.disk (pred.arms i u.val) N C β (table.sites i u)) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥pred.grid, ∀ β : P.box, dist β.val u.val.val ≤ a/N →
      Flight P table.disk (pred.arms i u.val) N C β (table.sites i u)) →
    let T := table.plan
    T.design = stationPilotDesign design O hO C → T.h₀ = pilotChosenPulse → (∀ i r, T.authorized i r) → 0 < T.ready →
    (∀ i, T.K i = κ i * frequency N i) → (∀ i r, (T.arms i r).sample = pilotRegisterSample) →
    ∀ {d₀ D₀ sep : ℝ}, PilotChosenBands N C d₀ D₀ sep T.K H →
    ∀ (sec : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
    (∀ l, (sec.upper l+1)/sec.lower l ≤ m) →
    sR ≤ sec.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ sec.lower l) →
    (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
      normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
    (∀ i : Fin 6, i.val < 2 → ∀ r,
      ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < design.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (Metric.closedBall (0 : Space3) 1) y (design.depth/(8*(N:ℝ))),
            χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    StationPilotPackets S T cost R R₁ →
    T.localizationError ≤ ζ N → (∀ i r, FlightPilotAxes T pilot i r) →
    (∀ i : Fin 6, i.val < 2 → ∀ r, stationRimOffset (T.arms i r) pilotChosenPulse_train (T.design.offset i)) →
    ∀ (Z₀ : StationAzimuthBasis modes) (q : Finset ℕ), (∀ i, Disjoint q (T.bands i).band) →
    ∀ u : ℝ, 0 < u →
    ∀ β : P.box,
    (∀ i : k.Ports, ∀ s, let H := Z₀.space q (stationAzimuthWindow N u i.2.1)
      ‖ampLp (f β i s) - H.starProjection (ampLp (f β i s))‖ ≤ η N) →
    (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
      ∀ side s, s ∈ bumpDates v (date side) →
        StationBandFrame (Z₀.space (T.bands i).band univ) N M (η N)
          (pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i))) →
    ∀ (W : ∀ θ, Writer w S P A E θ L C) (D : Reader w S A T)
      {σ : ℝ} {h : ℝ → ℝ} {ref : Apparatus x} (F : OscFrame w k.Ports)
      (hwidth : let r := k.s*b/((N:ℝ)*k.m)
        r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
      (sources : A.layout.Ports → Bool →
        StationPlacement.CompactAxis (P.D β.val) S L (2*σ) σ)
      (hclear : ∀ i s, StationLaunchClearance (sources i s)) (err : ℝ)
      (hc : StationSources.corrected b L err
        (fun i => held S P β L (2*σ) (A.sample β i.1 i.2))
        (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis F))
      (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z β.val) L (2*σ) F (groupAt k j none)))
      (hscale : ∀ j,
        let scale := (N:ℝ)*k.m/(b*k.s)
        let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
        scale/C ≤ gap ∧ gap ≤ C*scale)
      (e₀ : ℝ) (he₀ : 0 ≤ e₀)
      (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
    W β = stationCalibratedWriter A E β hL F sh sectors basis hx
      (zero_lt_one.trans_le hC) hwidth sources hclear err hc Q hscale →
    (∀ θ, (W θ).approximationError ≤ pilotDecay N 6) → D.approximationError ≤ pilotDecay N 6 →
    ∀ (g : P.box → A.layout.Ports → Bool → Amp),
    (∀ θ i s, StationLaunchGraph c ξ (g θ i s) ((P.right θ.val θ.property).f (A.rowSample θ i s)) ∧ FlightZeroMean (g θ i s)) →
    (∀ j v, ((W β).sources j v).axis = dilate L ((S [(P.z β.val,2*(W β).σ)]).direct (g β j v))) →
    (∀ r ∈ T.records, ∀ i j v, let θ := T.estimate r
      (D.sources r i j v).axis = dilate L ((S [(P.z θ.val,D.date r i)]).direct (g θ j.val v))) →
    StationPulseBounds (W β).h (W β).σ M₀ → StationPulseBounds D.h D.σ M₀ →
    (∀ i, ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame (Z₀.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) →
    (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
      StationBandFrame (Z₀.space q (stationAzimuthWindow N u i.1)) N M (η N)
        (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
    σ = stationWriterWidth k b/2 → 3*σ ≤ T.ready → D.σ = stationReaderWidth k b/2 →
    (∀ i, stationBeforeMean (Q i) - stationAfterMean (Q i) ≤ M₀*N*k.m/(k.s*b)) →
    e₀ ≤ M₀*N*k.cols/b →
    (∀ r ∈ T.records, ∀ i, D.allow r i = true) →
    ∀ {a₀ d₁ t₀ : ℝ}, StationReservedGeometry T D.cell a₀ d₁ t₀ → a₀+2 < C/2 →
    6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d₁ →
    (∀ r ∈ T.records, ∀ i, ∃ u : ℝ,
      let X := P.D (T.estimate r).val
      StationReservedCentre X (D.cell i.2.2) u ∧
      D.date r i = StationPlacement.date X u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i) →
    (∀ r ∈ T.records, ∀ i j s,
      let X := P.D (T.estimate r).val
      StationPlacement.fits X X.domain (StationPlacement.hits X (D.cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
        (Icc (D.date r i-D.σ) (D.date r i+D.σ)) (D.sources r i j s).footprint) →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun i => ((W β).sources i j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m₀ →
    (∀ v : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, v j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m₀*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    (∀ r ∈ T.records, ∀ i,
      let g' := fun j : AxisIndex ↥(A.layout.group i) =>
        dilate L⁻¹ (D.sources r i j.1 j.2).axis
      stationSynthesisBound g' m₀ ∧
      ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let z := toEnergy c (∑ j, v j • g' j)
        ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m₀*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    let Rcv := stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound
    ∀ ξ ≥ δ l, MarkAccess (W β) ξ ∧
    ∀ (decode : TripleDecoders Rcv E),
    (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
    OnTrial Rcv (W β) decode ξ ∧
      ∀ ρ, ∃ σ₀, Reduced (atPilot T (W β)) ρ σ₀ ∧
        PilotPrice T σ₀ (stateMean (W β).field x.D.energy) ∧ Accuracy T β σ₀ ∧
        ∀ mask, T.disk ∈ mask → Rcv.placementLoss β mask σ₀ ≤ ξ := by
  obtain ⟨dTrial, hdTrial, trial⟩ := stationLaunchTrial w hF hS hτ hLift hRadius sh sectors basis hx
  obtain ⟨dMark, hdMark, mark⟩ := stationMarkCalibration w hF hS sh sectors basis hx
  refine ⟨min dTrial dMark, lt_min hdTrial hdMark, ?_⟩
  intro χ hχ p₀ b B hDate cap probe hCap hSpherical hSmall fitted lines entrancePrice entrance
    Cinv V hRead I hI J design κ O hO hκ P χrim faces equator cost K R R₁ a H m sR sG sat
    transport hK hR hR₁ ha hH hm hsR hsG hSat hMargin n hn ρ γ M₀ G R₂ m₀ hρ hγ hM₀ hG hR₂ hm₀
  have hSize (θ : Param) (hθ : θ ∈ closedBall p₀ B.r) :
      xNorm 6 (energyData c (B.z θ)) < dTrial :=
    (probe.size θ hθ).trans_le (hCap.trans (min_le_left _ _))
  have hb : 0 < b := (B.D p₀).regular.2.2.2.2.1
  obtain ⟨CTrial, hCTrial, trialCap⟩ := trial B hDate probe hSmall hSize lines entrance
    V I hI J design κ O hO hκ equator cost transport hK hR hR₁ ha hH hm hsR hsG hSat
    hMargin hn hρ hγ hM₀ hG.le hR₂ hm₀
  obtain ⟨CMark, _, markCap⟩ := mark probe hτ (hCap.trans (min_le_right _ _)) hSpherical
    hSmall fitted lines V hRead I hI faces transport hb hρ (zero_lt_one.trans_le hM₀) hγ hM₀ hG hn hm₀
  refine ⟨max CTrial CMark, hCTrial.trans (le_max_left _ _), ?_⟩
  intro C hCapC hC M hM η ζ hη hηRapid hζ hζRapid scale levels hScale hBands hCount
  obtain ⟨δTrial, hδTrial, hRapidTrial, trialScale⟩ := trialCap C
    ((le_max_left _ _).trans hCapC) hC hM hη hηRapid hζ hζRapid levels hScale hBands hCount
  obtain ⟨δMark, hδMark, hRapidMark, markScale⟩ := markCap C
    ((le_max_right _ _).trans hCapC) hC hM hη hηRapid hζ hζRapid levels hScale hBands hCount
  refine ⟨fun l => δTrial l + δMark l, fun l => add_nonneg (hδTrial l) (hδMark l),
    station_rapid_add hRapidTrial hRapidMark, ?_⟩
  filter_upwards [trialScale, markScale] with l trialN markN
  intro N k A C₅ E hFive hLevel hLow hDensity hRows hCols h f hAxes hPortAxes hVary hVary'
    pilot hPilot hPilotValid
  have trialL := trialN A E hLevel hLow hDensity hRows hCols hAxes hVary hVary' hPilot hPilotValid
  have markL := markN A hLevel hLow hDensity hRows hCols hPortAxes hVary' hVary E hFive κ
  filter_upwards [trialL, markL] with L trialAt markAt
  intro hL
  obtain ⟨ξTrial, hξTrial, trialTable⟩ := trialAt hL
  obtain ⟨ξMark, hξMark, markTable⟩ := markAt hL
  refine ⟨min ξTrial ξMark, lt_min hξTrial hξMark, ?_⟩
  intro pred table hRimFlight hGrazingFlight T hDesign hPulse hAuthorize hReady hCarrier hSamples
    d₀ D₀ sep hChosen sec ε calibrated hMesh hLower hLower' hNorm hSite packets hLoc hPilotAxes
    hOffset Z₀ q hq u hu β hProjection hBumps W D σ h₀ ref X hwidth sources hclear err hc Q hscale
    e₀ he₀ bound hWriter hApprox hApprox' g hGraph hWriterAxis hReaderAxis hWritePulse hReadPulse
    hWriteFrame hReadFrame hWriteWidth hWait hReadWidth hGap hReaderGap hAllow a₀ d₁ t₀ hGeometry
    hClearance hScaled hCentre hFits writeAxes ω hSynth hEnergy hReadSynth Rcv ξ hξ
  have hGraphAt {tol : ℝ} (hTol : min ξTrial ξMark ≤ tol) (θ : P.box)
      (i : A.layout.Ports) (s : Bool) :
      StationLaunchGraph c tol (g θ i s) (h θ i s) ∧ FlightZeroMean (g θ i s) := by
    obtain ⟨⟨hAmp, hNorm, hDomain, hEnergy⟩, hMean⟩ := hGraph θ i s
    exact ⟨⟨hAmp, hNorm.trans hTol, hDomain, hEnergy.trans hTol⟩, hMean⟩
  constructor
  · exact markTable T hCarrier hAuthorize β W D X hwidth sources hclear err hc Q hscale e₀ he₀ bound
      hWriter (fun j s => ⟨g β j s, (hGraphAt (min_le_right _ _) β j s).1,
        (hGraphAt (min_le_right _ _) β j s).2, hWriterAxis j s⟩)
      Z₀ hq hu hWriteWidth hWritePulse (hApprox β) hSynth hEnergy hGap hWriteFrame hProjection
      ξ ((le_add_of_nonneg_left (hδTrial l)).trans hξ)
  · intro decode hDecode
    exact trialTable table hRimFlight hGrazingFlight hDesign hPulse hReady hCarrier hSamples
      hChosen sec calibrated hMesh hLower hLower' hNorm hSite packets hLoc hPilotAxes hOffset Z₀ q hq u hu
      β hBumps W D X hwidth sources hclear err hc Q hscale e₀ he₀ bound hWriter hApprox hApprox'
      g (hGraphAt (min_le_left _ _)) hWriterAxis hReaderAxis hWritePulse hReadPulse hWriteFrame
      hReadFrame hWriteWidth hWait hReadWidth hGap hReaderGap hAllow hGeometry hClearance hScaled
      hCentre hFits hSynth hEnergy hReadSynth decode hDecode ξ
      ((le_add_of_nonneg_right (hδMark l)).trans hξ)

end QG.Scalar.Measurements.Stations
