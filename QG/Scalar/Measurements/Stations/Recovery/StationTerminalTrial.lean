import QG.Scalar.Measurements.Stations.StationChosenLaw
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalRows
import QG.Scalar.Measurements.Stations.Readout.StationOccupiedTrials
import QG.Scalar.Measurements.Stations.Recovery.StationOccupiedOnTrial
import QG.Scalar.Measurements.Stations.StationPricesCalibrated
import QG.Scalar.Measurements.Stations.Readout.StationReaderSupport

/-! The actual calibrated receiver on the occupied written state. -/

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

private theorem terminalTrial_error {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {f g : ℕ → ℝ} (hf : ∀ N, 0 < f N) (hg : ∀ N, 0 < g N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) f)
    (hs : rapid atTop (fun N : ℕ => (N:ℝ)) g) :
    let err := fun l => f (n l) + g (n l)
    rapid atTop (fun l => n l) err ∧
    rapid atTop (fun l => n l) (fun l => 4 * err l) ∧
    ∀ᶠ l in atTop, 3 * err l ≤ (pilotDecay (n l) 4)^2 := by
  intro err
  have h : rapid atTop (fun l => n l) err := by
    intro p hp
    obtain ⟨A,hA,hRate⟩ := station_rapid_add (N := id) hr hs p hp
    exact ⟨A,hA,hn.eventually hRate⟩
  refine ⟨h,?_,?_⟩
  · intro p hp
    obtain ⟨A,hA,hRate⟩ := h p hp
    refine ⟨4*A,by positivity,?_⟩
    filter_upwards [hRate] with l hl
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  · obtain ⟨A,hA,hRate⟩ := h 9 (by norm_num)
    have hLarge : ∀ᶠ l in atTop, 3*A ≤ (n l:ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop _)
    filter_upwards [hRate,hLarge,hn.eventually_gt_atTop 0] with l hl hN hPos
    have h₀ : 0 < err l := add_pos (hf _) (hg _)
    change |err l| ≤ A * |pilotDecay (n l) 9| at hl
    rw [abs_of_pos h₀,abs_of_pos (pilotDecay_pos hPos 9)] at hl
    calc
      3 * err l ≤ 3 * (A * pilotDecay (n l) 9) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ (n l:ℝ) * pilotDecay (n l) 9 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hN (pilotDecay_pos hPos _).le
      _ = (pilotDecay (n l) 4)^2 := by
        rw [show (n l:ℝ) = pilotDecay (n l) (-1) by simp [pilotDecay],
          pilotDecay_mul hPos,pilotDecay_pow]
        norm_num

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

/-- The cap is fixed before the size sequence. One rapid error precedes
the compact menus at that size and the dilation. At the installed table
the same reduced state has the pilot price, accuracy for all allowed G,
and the placement bound for every active mask. -/
theorem stationTerminalTrial (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), 4*b < τ →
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
    ∀ {data pilot : Set Amp},
    IsCompact (ampLp '' data) → (∀ f ∈ data, Amplitude f) →
    IsCompact (ampLp '' pilot) → (∀ f ∈ pilot, Amplitude f) →
    ∀ᶠ L in atTop, ∀ (hL : 0 < L) {pred : PilotPrediction w P N L C} (table : PilotPlanTable pred),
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
    (∀ j v, let f := dilate L⁻¹ ((W β).sources j v).axis
      f ∈ data ∧ FlightZeroMean f) →
    (∀ r ∈ T.records, ∀ i j v, let f := dilate L⁻¹ (D.sources r i j v).axis
      f ∈ data ∧ FlightZeroMean f) →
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
  have hFock : x.F = sectors.fock c.hbar := by unfold Realized.F; rw [hx]; rfl
  obtain ⟨d₁,hd₁,law⟩ := stationChosenLaw w hF hS hτ
  obtain ⟨d₂,hd₂,trials⟩ := stationOccupiedTrials w hF hS hτ sh sectors basis hx
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro χ hχ p₀ b B hb hSize lines A₀ entrance Cinv V I hI J design κ O hO hκ P χrim equator
    cost K R R₁ a H m sR sG sat transport hK hR hR₁ ha hH hm hsR hsG hSat hMargin n hn ρ γ M₀ G R₂
    m₀ hρ hγ hM₀ hG hR₂ hm₀
  have hPos := zero_lt_one.trans_le hM₀
  obtain ⟨C₁,hC₁,R₀,hR₀,lawCap⟩ := law B (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).1)
    V I hI J design κ O hO hκ cost transport hK hR hR₁ ha hH hm hsR hsG hMargin
  obtain ⟨C₂,hC₂,_,_,trialCap⟩ := trials B hb (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).2)
    V I hI equator hn hρ hγ hPos hM₀ hG hR₂ hm₀ hR₀
  obtain ⟨C₃,_,prices⟩ := stationPrices_calibrated hF B.spans.1 design hSat cost O
    (fun _ => R) κ hO (fun _ => hR) (fun i => (hκ i).le) hM₀ hPos.le entrance hτ V I hI sh sectors basis hx
  refine ⟨max (max C₁ C₂) C₃,hC₁.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro C hCap hC M hM η ζ hη hr hζ hs scale levels hScale hBands hCount
  obtain ⟨h₁₂,h₃⟩ := max_le_iff.mp hCap
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁₂
  obtain ⟨eLaw,heLaw,reLaw,hLaw⟩ := lawCap C h₁
  obtain ⟨eTerm,heTerm,reTerm,hTerminal⟩ := stationTerminalRows hF lines hτ V I hI sh sectors basis hx
    B.spans.1 hPos hPos (stationPilotDesign design O hO C) pilotChosenPulse_shape
    hK hC hR hM (stationPilotSpectra cost) hη hr hζ hs transport
  let err := fun l => eLaw (scale l) + eTerm (scale l)
  have he (l : ℕ) : 0 ≤ err l := add_nonneg (heLaw _).le (heTerm _).le
  obtain ⟨heRate,h4Rate,hSmall⟩ := terminalTrial_error hScale heLaw heTerm reLaw reTerm
  obtain ⟨δ,hδ,hRapid,hTrial⟩ :=
    trialCap C h₂ hM hη hr levels hScale hBands hCount he heRate
  refine ⟨fun l => δ l + 4*err l,fun l => add_nonneg (hδ l)
    (mul_nonneg (by norm_num) (he l)),station_rapid_add hRapid h4Rate,?_⟩
  have support := B.station_readerSupport F.base hLift hRadius hτ V I hI (w := w) (S := S) (C := C)
  filter_upwards [hTrial,hSmall,hScale.eventually hLaw,hScale.eventually hTerminal,
    hScale.eventually support,hScale.eventually_gt_atTop 0] with l trial small lawN terminal supports hN
  intro N k A C₅ E hLevel hLow hDensity hRows hCols h f hAxes hVary hVary' data pilot
    hData hDataValid hPilot hPilotValid
  have columns := terminal A hRows hCols E κ (pilotDecay N 6) hData hDataValid hPilot hPilotValid
  filter_upwards [columns,prices] with L terminalL pricesL
  intro hL pred table hRimFlight hGrazingFlight T hDesign hPulse hReady hCarrier hSamples
    d₀ D₀ sep hChosen sec ε calibrated hMesh hLower hLower' hNorm hSite packets hLoc hPilotAxes
    hOffset Z₀ q hq u hu β hBumps
  obtain ⟨hPaired,actualLaw⟩ := lawN table hL hRimFlight hGrazingFlight hDesign hPulse hReady
    hCarrier hSamples hChosen sec calibrated hMesh hLower hLower' hNorm hSite packets
  have traces := packets.traces hF hR hL hN (B := sat)
    (fun t => by rw [hDesign]; exact hSat t) hκ hCarrier hOffset
  have hReturn (i r) : returnedBand S T i r β := by
    obtain ⟨_,_,_,hArms,_⟩ := calibrated
    exact (hArms i r).2.2.1 β
  obtain ⟨V₀,hPath,terminalB⟩ :=
    terminalL hL T Z₀ q hq u hu table.plan_authorized hCarrier hDesign hPulse hLoc
      hPilotAxes traces hPaired hNorm (fun i r _ _ _ _ _ hs => (packets.force i r hs).1) β hReturn hBumps
  obtain ⟨prob,hDist,hAccuracy,hWeights⟩ := actualLaw β sectors hFock V₀ hPath
  intro W D σ h₀ ref X hwidth sources hclear ξ₀ hc Q hscale e₀ he₀ bound hWriter hApprox hApprox'
    hWriteData hReadData hWritePulse hReadPulse hWriteBand hReadBand hσ ht hσ' hDrop hLevel'
    hAllow a₀ d₀' t₀ hReserve hRoom hPad hDates hFits g ω hSynthesis hGraph hLocal Rcv
  have hσW : (W β).σ = σ := by rw [hWriter]; rfl
  have hPulseW : StationPulseBounds h₀ σ M₀ := by
    rw [hWriter] at hWritePulse
    exact hWritePulse
  have hPrice := pricesL C h₃ W D hL X (zero_lt_one.trans_le hC) hwidth sources hclear ξ₀ hc Q
    hscale e₀ he₀ bound hWriter hN hRows hCols hσ hσ' hDrop hLevel' hPulseW hReadPulse
    hPulse hDesign hCarrier hOffset packets.budget
  have hSupport := supports D hReserve hRoom hPad hDates
    (by rw [hσ']; ring) hFits β
  obtain ⟨hProb,hSum,hBad,hMoment,hPlace⟩ := hWeights D hAllow hSupport
  obtain ⟨Y,Z,z,hz,hCal,hGap,hPaths⟩ := terminalB W D X hwidth sources hclear ξ₀ hc Q hscale
    e₀ he₀ bound hWriter (hApprox β) hApprox' hWriteData hReadData hWritePulse hReadPulse
    hWriteBand hReadBand
  have hCharge (i : Fin k.s) : |Z.drop i| ≤ M₀*N*k.m/(k.s*b) := by
    have hPosGap : 0 ≤ stationBeforeMean (Q i) - stationAfterMean (Q i) :=
      (show 0 ≤ (N:ℝ)*k.m/(b*k.s)/C from by
        have := B.spans.1
        have := zero_lt_one.trans_le hC
        positivity).trans (hscale i).1
    rw [hGap,hWriter]
    change |stationBeforeMean (Q i) - stationAfterMean (Q i)| ≤ _
    rw [abs_of_nonneg hPosGap]
    exact hDrop i
  have hErr₁ : eLaw N ≤ err l := le_add_of_nonneg_right (heTerm _).le
  have hErr₂ : eTerm N ≤ err l := le_add_of_nonneg_left (heLaw _).le
  obtain ⟨hWord,hTest,hPhysical⟩ := hPaths (err l) hErr₂
  have hTime : 3*(W β).σ ≤ T.ready := by rw [hσW]; exact ht
  change Z.calibrated sh sectors basis hx = Rcv at hCal
  refine Eq.mp (congrArg (fun R : Reader w S A T =>
    ∀ decode : TripleDecoders R E,
    (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
    ∀ ξ ≥ δ l + 4*err l, OnTrial R (W β) decode ξ ∧
      ∀ ρ, ∃ σ₀, Reduced (atPilot T (W β)) ρ σ₀ ∧
        PilotPrice T σ₀ (stateMean (W β).field x.D.energy) ∧ Accuracy T β σ₀ ∧
        ∀ mask, T.disk ∈ mask → R.placementLoss β mask σ₀ ≤ ξ) hCal) ?_
  intro decode hDecode ξ hξ
  obtain ⟨_,hRecord,hTests⟩ := trial A hLevel hLow hDensity hRows hCols hAxes hVary hVary'
    Z Z₀ hq hu (hσW.trans hσ) hWritePulse hσ' hApprox hApprox' hSynthesis hGraph hGap hCharge
    hWriteBand decode hDecode z hz (z 0) (hz.norm_eq_one 0) table.plan_authorized V₀ prob hProb hSum
    (hDist.trans hErr₁) (by
      refine le_trans (le_of_eq ?_) (hBad.trans hErr₁)
      apply Finset.sum_congr rfl
      intro r _
      apply congrArg (prob r.val * ·)
      exact congrArg (fun d => @ite ℝ
        (‖(T.estimate r.val).val-β.val‖ ≤ pilotDecay N (31/8) ∧ ¬D.vetoed five r.val)
        d 0 1) (Subsingleton.elim _ _)) hMoment
    (fun r _ _ i _ => hLocal r.val r.property i) hWord hTest hPhysical
  have hδξ := (le_add_of_nonneg_right (a := δ l)
    (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (he l))).trans hξ
  have h4ξ : 4*err l ≤ ξ := (le_add_of_nonneg_left (hδ l)).trans hξ
  have hPlace' (mask : Mask) (σ₀ : State x.H) :
      (Z.calibrated sh sectors basis hx).placementLoss β mask σ₀ ≤
        err l + pilotRecordDistance T (T.probability σ₀) prob :=
    (hPlace mask σ₀).trans (add_le_add_left hErr₁ _)
  refine ⟨stationOccupiedOnTrial (W β) _ decode prob hδξ h4ξ hTime ?_ hPlace' hRecord hTests,?_⟩
  · rw [hCal]
    exact hPrice
  intro ρ₀
  obtain ⟨σ₀,hReduced,hPrice₀⟩ := hPrice.2.2.2 ρ₀
  have hRec := hRecord ρ₀ σ₀ hReduced
  refine ⟨σ₀,hReduced,hPrice₀,hAccuracy σ₀ (hRec.trans small),fun mask _ => ?_⟩
  exact (hPlace' mask σ₀).trans (by linarith only [hRec,h4ξ])

end QG.Scalar.Measurements.Stations
