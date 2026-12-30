import QG.Scalar.Measurements.Stations.Recovery.StationTerminalTrial
import QG.Scalar.Measurements.Stations.Optics.StationLaunchLabels

/-! The terminal station trial on actual varying launch rows. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Classical Interval InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical Canonical.StationSources Canonical.StationFlags Canonical.Stations Fields
open ScalarModel.Stations (Record groupAt frequency)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem launchTrial_eventually {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) {P : ℝ → Set Amp → Prop}
    (hP : ∀ T : Set Amp, IsCompact (ampLp '' T) → (∀ f ∈ T, Amplitude f) →
      ∀ᶠ L in atTop, P L T) :
    ∀ᶠ L in atTop, ∀ D : Set Amp, D.Finite →
      (∀ g ∈ D, Amplitude g ∧ ∃ f ∈ K, normAmp (g-f) ≤ L⁻¹) →
      ∃ T : Set Amp, D ⊆ T ∧ P L T :=
  stationLaunchCompact hK hValid
    (fun L D => ∃ T : Set Amp, D ⊆ T ∧ P L T) (fun T hT hTV => by
      filter_upwards [hP T hT hTV] with L hL
      exact fun _ hDT => ⟨T, hDT, hL⟩)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}


/-- The terminal trial uses the actual returned launch rows. Its rapid
error and cap are inherited from the terminal trial. At fixed dilation
one input tolerance serves all the subsequent writer and pilot choices. -/
theorem stationLaunchTrial (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), 4*b < τ →
    ∀ {cap : ℝ}, StationProbeBox B cap → cap ≤ min e.small (e.time/τ) →
    (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    (∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) → FlightLines w S B D) →
    ∀ {A₀ : ℝ}, B.EntrancePrices w A₀ →
    ∀ {Cinv : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (design : PilotSettings.Design) (κ O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {K R R₁ a H m sR sG sat : ℝ},
    StationAngularTransport S P K → 1 ≤ K → 0 ≤ R → 0 ≤ R₁ → 0 < a →
    1 ≤ H → 0 ≤ m → 0 < sR → 0 < sG → (∀ t, |design.saturation t| ≤ sat) →
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ design.saturationRadius-1 →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {ρ γ M₀ G R₂ m₀ : ℝ},
    0 < ρ → 0 < γ → 1 ≤ M₀ → 0 ≤ G → 0 ≤ R₂ → 1 ≤ m₀ →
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
    ∀ (A : Slots P k) {C₅ : Encoder} (E : Code k C₅),
    k.level = n → ρ*N ≤ (k.rows:ℝ) → γ*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s →
    (A.layout.rows:ℝ) ≤ M₀*N → (k.cols:ℝ)*k.s ≤ M₀*(N:ℝ)^2 →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    let f := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) →
    StationVaryArray S P N R₂ h → StationVaryArray S P N R₂ f →
    ∀ {pilot : Set Amp},
    IsCompact (ampLp '' pilot) → (∀ f ∈ pilot, Amplitude f) →
    ∀ᶠ L in atTop, ∀ (hL : 0 < L), ∃ ξ > (0:ℝ), ∀ {pred : PilotPrediction w P N L C} (table : PilotPlanTable pred),
    (∀ i : Fin 6, i.val < 2 → ∀ u : ↥pred.grid, ∀ β : P.box,
      Flight P table.disk (pred.arms i u.val) N C β (table.sites i u)) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥pred.grid, ∀ β : P.box, dist β.val u.val.val ≤ a/N →
      Flight P table.disk (pred.arms i u.val) N C β (table.sites i u)) →
    let T := table.plan
    T.design = stationPilotDesign design O hO C → T.h₀ = pilotChosenPulse → 0 < T.ready →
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
    ∀ (decode : TripleDecoders Rcv E),
    (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
    ∀ ξ ≥ δ l, OnTrial Rcv (W β) decode ξ ∧
      ∀ ρ, ∃ σ₀, Reduced (atPilot T (W β)) ρ σ₀ ∧
        PilotPrice T σ₀ (stateMean (W β).field x.D.energy) ∧ Accuracy T β σ₀ ∧
        ∀ mask, T.disk ∈ mask → Rcv.placementLoss β mask σ₀ ≤ ξ := by
  obtain ⟨d, hd, hTerminal⟩ := stationTerminalTrial w hF hS hτ hLift hRadius sh sectors basis hx
  refine ⟨d, hd, ?_⟩
  intro χ hχ p₀ b B hb cap probe hCapSmall hSize lines A₀ entrance Cinv V I hI J design κ O hO hκ
    P χrim equator cost K R R₁ a H m sR sG sat transport hK hR hR₁ ha hH hm hsR hsG hSat hMargin
    n hn ρ γ M₀ G R₂ m₀ hρ hγ hM₀ hG hR₂ hm₀
  obtain ⟨C₀, hC₀, hTerminalCap⟩ := hTerminal B hb hSize lines entrance V I hI J design κ O hO hκ
    equator cost transport hK hR hR₁ ha hH hm hsR hsG hSat hMargin hn hρ hγ hM₀ hG hR₂ hm₀
  refine ⟨C₀, hC₀, ?_⟩
  intro C hCap hC M hM η ζ hη hηRapid hζ hζRapid scale levels hScale hBands hCount
  obtain ⟨δ, hδ, hRapid, hTerminalScale⟩ := hTerminalCap C hCap hC hM hη hηRapid hζ hζRapid
    levels hScale hBands hCount
  refine ⟨δ, hδ, hRapid, ?_⟩
  filter_upwards [hTerminalScale] with l hTerminalN
  intro N k A C₅ E hLevel hLow hDensity hRows hCols h f hAxes hVary hVary' pilot hPilot hPilotValid
  have hValid (θ : P.box) (i : A.layout.Ports) (s : Bool) : Amplitude (h θ i s) :=
    ((P.right θ.val θ.property).norm _ (A.rowShape θ i s).1.1).1
  obtain ⟨compactRows, hCompact, hCompactValid, hLabels⟩ :=
    stationLaunchLabels hF hS probe hτ hCapSmall V I hI hValid hVary
  have hAfter := launchTrial_eventually hCompact hCompactValid (fun data hData hDataValid =>
    hTerminalN A E hLevel hLow hDensity hRows hCols hAxes hVary hVary'
      (data := data) (pilot := pilot) hData hDataValid hPilot hPilotValid)
  filter_upwards [hAfter] with L hTrialL
  intro hL
  obtain ⟨ξ, hξ, hClose⟩ := hLabels L hL
  refine ⟨ξ, hξ, ?_⟩
  intro pred table hRimFlight hGrazingFlight T hDesign hPulse hReady hCarrier hSamples
    d₀ D₀ sep hChosen sec ε calibrated hMesh hLower hLower' hNorm hSite packets hLoc hPilotAxes
    hOffset Z₀ q hq u hu β hBumps W D σ h₀ ref X hwidth sources hclear err hc Q hscale e₀ he₀ bound
    hWriter hApprox hApprox' g hGraph hWriterAxis hReaderAxis
  have hUndo (g : Amp) : dilate L⁻¹ (dilate L g) = g := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) g
  let writeAxis (j : A.layout.Ports) (s : Bool) := dilate L⁻¹ ((W β).sources j s).axis
  let readAxis (r : Record) (i : StationRows.Group k A.layout.rows)
      (j : ↥(A.layout.group i)) (s : Bool) := dilate L⁻¹ (D.sources r i j s).axis
  have hNearWrite (j : A.layout.Ports) (s : Bool) :
      Amplitude (writeAxis j s) ∧ FlightZeroMean (writeAxis j s) ∧
        ∃ f ∈ compactRows, normAmp (writeAxis j s - f) ≤ L⁻¹ := by
    dsimp only [writeAxis]
    rw [hWriterAxis j s, hUndo]
    exact hClose β _ (Ioo_subset_Icc_self (stationWriter_inside (W β))) j s (g β j s)
      (hGraph β j s).1 (hGraph β j s).2
  have hNearRead (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
      (j : ↥(A.layout.group i)) (s : Bool) :
      Amplitude (readAxis r i j s) ∧ FlightZeroMean (readAxis r i j s) ∧
        ∃ f ∈ compactRows, normAmp (readAxis r i j s - f) ≤ L⁻¹ := by
    dsimp only [readAxis]
    rw [hReaderAxis r hr i j s, hUndo]
    exact hClose (T.estimate r) _ (Ioo_subset_Icc_self (stationReader_inside D r hr i))
      j.val s (g (T.estimate r) j.val s) (hGraph (T.estimate r) j.val s).1 (hGraph (T.estimate r) j.val s).2
  let writes := range (fun p : A.layout.Ports × Bool => writeAxis p.1 p.2)
  let reads := range (fun p : ↥T.records × (Σ i : StationRows.Group k A.layout.rows, ↥(A.layout.group i) × Bool) =>
    readAxis p.1.val p.2.1 p.2.2.1 p.2.2.2)
  obtain ⟨data, hData, hRun⟩ := hTrialL (writes ∪ reads)
    ((finite_range _).union (finite_range _)) (by
      intro z hz
      rcases hz with ⟨⟨j,s⟩,rfl⟩ | ⟨⟨r,i,j,s⟩,rfl⟩
      · exact ⟨(hNearWrite j s).1, (hNearWrite j s).2.2⟩
      · exact ⟨(hNearRead r.val r.property i j s).1, (hNearRead r.val r.property i j s).2.2⟩)
  have hWriteData (j : A.layout.Ports) (s : Bool) :
      writeAxis j s ∈ data ∧ FlightZeroMean (writeAxis j s) :=
    ⟨hData (Or.inl (mem_range_self (j,s))), (hNearWrite j s).2.1⟩
  have hReadData (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
      (j : ↥(A.layout.group i)) (s : Bool) : readAxis r i j s ∈ data ∧ FlightZeroMean (readAxis r i j s) :=
    ⟨hData (Or.inr (show readAxis r i j s ∈ reads from ⟨(⟨r,hr⟩,⟨i,j,s⟩), rfl⟩)),
      (hNearRead r hr i j s).2.1⟩
  exact hRun hL table hRimFlight hGrazingFlight hDesign hPulse hReady hCarrier hSamples
    hChosen sec calibrated hMesh hLower hLower' hNorm hSite packets hLoc hPilotAxes hOffset Z₀ q hq u hu
    β hBumps W D X hwidth sources hclear err hc Q hscale e₀ he₀ bound hWriter hApprox hApprox'
    hWriteData hReadData

end QG.Scalar.Measurements.Stations
