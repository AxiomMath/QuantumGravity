import QG.Scalar.Measurements.Stations.StationCalibratedCharges
import QG.Scalar.Measurements.Stations.StationLaunchAccess
import QG.Scalar.Measurements.Stations.Optics.StationLaunchFrames
import QG.Scalar.Measurements.Stations.StationLaunchInstallation
import QG.Scalar.Measurements.Stations.StationLaunchMenus
import QG.Scalar.Measurements.Stations.StationLaunchNetwork
import QG.Scalar.Measurements.Stations.StationLaunchPilots
import QG.Scalar.Measurements.Stations.Optics.StationLaunchScales
import QG.Scalar.Measurements.Stations.StationLaunchTables
import QG.Scalar.Measurements.Stations.StationPilotIncoming
import QG.Scalar.Measurements.Stations.StationTablePrices

/-! One physical installation for all marks, records, allowed masks and code tests. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory Metric ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition
open Canonical Canonical.StationSources Canonical.StationFlags Canonical.Stations Fields
open ScalarModel.Stations (Record groupAt frequency)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open scoped Classical Interval InnerProductSpace Topology
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate
open QG.Approximation
open private stationMarkTested_rapid_comp from QG.Scalar.Measurements.Stations.Readout.StationMarkTested

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

private theorem launchGraph_relax {u v : Amp} {η ξ : ℝ} (h : StationLaunchGraph c η u v)
    (hle : η ≤ ξ) : StationLaunchGraph c ξ u v :=
  ⟨h.1,h.2.1.trans hle,h.2.2.1,h.2.2.2.trans hle⟩

private theorem launchWriterSlack {η K ε₀ κ : ℝ} {N : ℕ}
    (hη : 0 < η) (hK : 1 ≤ K) (hε : 0 < ε₀) (hκ : 0 < κ) (hN : 0 < N) :
    ∃ ε ∈ Ioc (0:ℝ) ε₀, ε ≤ 2*η ∧ ε^2 ≤ κ*N ∧ K*ε ≤ η := by
  have hk := zero_lt_one.trans_le hK
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let ε := min ε₀ (min (2*η) (min (η/K) (Real.sqrt (κ*N))))
  have h : 0 < ε := by dsimp only [ε]; positivity
  have hle : ε ≤ ε₀ ∧ ε ≤ 2*η ∧ ε ≤ η/K ∧ ε ≤ Real.sqrt (κ*N) := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  refine ⟨ε,⟨h,hle.1⟩,hle.2.1,?_,?_⟩
  · exact (pow_le_pow_left₀ h.le hle.2.2.2 2).trans_eq (Real.sq_sqrt (by positivity))
  · rw [mul_comm]
    exact (le_div_iff₀ hk).mp hle.2.2.1

/-- The menu fixes the data aperture. The pilot fills the complementary
bands before the register tail, and the launch tolerance is chosen after
the occupied comparison has fixed its error. -/
theorem stationLaunchRealization (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius) (htime : e.time ≤ F.time)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), 4*b < τ →
    ∀ {cap : ℝ} (_probe : StationProbeBox B cap),
    cap ≤ d → cap ≤ stationSphericalCap e hτ → cap ≤ min e.small (e.time/τ) →
    StationFittedMarks w S B hτ →
    (∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) → FlightLines w S B D) →
    ∀ {entrancePrice : ℝ}, B.EntrancePrices w entrancePrice →
    ∀ {Cinv : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true Cinv)
      (_read : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B),
    let P := B.prior hτ V I hI
    BothFaces w S P → (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ {K ρ D : ℝ}, StationAngularTransport S P K → 1 ≤ K → 0 < ρ →
    ∀ {f : P.box → StationPlacement.Cell → Bool → ℝ → ℝ},
    StationLaunchMenus w S P f ρ D →
    (∀ l ∈ Ioo (0:ℝ) D, StationLaunchPilots w S P J K l D) →
    ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C ≥ C₀,
      ∃ U : Network w S P, U.C = C ∧ U.C₅ = fiveEncoder ∧ (∀ j, (U.k j).level = n) ∧
        Survey U ∧ Nonempty (StationNetworkPrices U) := by
  obtain ⟨d₁,hd₁,access⟩ := stationLaunchAccess w hF hS hτ hLift hRadius sh sectors basis hx
  obtain ⟨d₂,hd₂,M,hM,tables⟩ :=
    stationLaunchTables hF hFlow hLift hRadius htime w sh sectors basis hx hτ
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro χ hχ p₀ b B hDate cap probe hCap hSph hSmall marks lines price entrance Cinv V read I hI J
    P faces equator K ρ D transport hK hρ f menus pilots
  obtain ⟨d,_,v,_,p,Z,a,ha,γ,hγ,E₀,_,K₀,_,H₀,_,θerr,η,hErrors,_,hηRapid,
    G,hG,R₂,hR₂,a₀,ha₀,d₀,hd₀,arrays⟩ := menus.menus
  have hη (N : ℕ) := (hErrors N).2
  obtain ⟨design,κ,O,hO,hκ,cost,R,R₁,radius,H,m,sR,sG,hR,hR₁,hRadiusFit,hH,hm,hsR,hsG,
    hSat,hMargin,Cpilot,hCpilot,pilotCap⟩ :=
    pilots (a/2) ⟨half_pos ha.1,(half_lt_self ha.1).trans ha.2⟩
  have hSeed (θ : Param) (hθ : θ ∈ closedBall p₀ B.r) :=
    (probe.size θ hθ).trans_le (hCap.trans (min_le_right d₁ d₂))
  obtain ⟨κ₀,hκ₀,m₀,hm₀,tableCap⟩ := tables B hSeed V I hI equator G hG
  obtain ⟨five,R₀,hGR,hMR,n,hn,hGap,M₀,hM₀,hρ₀,hγ₀,hWriterRate,hReaderRate,
    Cscale,hCscale,N,k,E,hN,hs,hCounts,scales⟩ :=
    stationLaunchScales hG hM hm₀ hκ₀ hρ hγ hd₀ B.spans.1 (show 0 < P.time from half_pos hτ)
  obtain ⟨Caccess,_,accessCap⟩ := access B hDate probe (hCap.trans (min_le_left _ _)) hSph hSmall
    marks lines entrance V read I hI J design κ O hO hκ faces equator cost transport hK hR hR₁
    hRadiusFit hH hm hsR hsG hSat hMargin hn (half_pos hρ) (half_pos hγ) hM₀ hG hR₂.le hm₀
  obtain ⟨Cspace,_,space⟩ :=
    stationLaunchInstallation (S := S) P w (zero_lt_one.trans_le hM₀) hG
  obtain ⟨Cin,_,priceAt⟩ := stationPilotIncoming (w := w) (P := P) hF B.spans.1
    design hSat cost O κ hO hκ hR
  let Cmin := max Cpilot (max Cscale (max Caccess (max Cspace (max Cin (8*(a₀+4))))))
  refine ⟨Cmin,hCpilot.trans (le_max_left _ _),n,hn,?_⟩
  intro C hCmin
  simp only [Cmin,max_le_iff] at hCmin
  obtain ⟨hPilot,hScale,hAccess,hSpace,hIn,hClear⟩ := hCmin
  have hC := hCpilot.trans hPilot
  have hCpos := zero_lt_one.trans_le hC
  obtain ⟨hLevelCap,hCount,pulses⟩ := scales C hScale
  obtain ⟨ε,ζ,hε,hζ,hζRapid,plans⟩ := pilotCap C hPilot
  obtain ⟨M₁,hM₁,η₁,hη₁,hη₁Rapid,frames⟩ :=
    probe.launchFrames (w := w) hτ hSph V read I hI hK hρ hγ hCpos hG.le cost
      hη hζ hηRapid hζRapid transport
  obtain ⟨δ₀,hδ₀,hδ₀Rapid,accessScale⟩ :=
    accessCap C hAccess hC hM₁ hη₁ hη₁Rapid hζ hζRapid k hN hs (fun j => (hCount j).2.2)
  let δ (j : ℕ) := δ₀ j + (2*η (N j) + ζ (N j))
  have hδ (j : ℕ) : 0 ≤ δ j :=
    add_nonneg (hδ₀ j) (add_nonneg (mul_nonneg zero_le_two (hη _).le) (hζ _).le)
  have hδRapid : rapid atTop (fun j => N j) δ := by
    have he := stationMarkTested_rapid_comp hN hηRapid
    simpa only [δ,two_mul] using
      station_rapid_add hδ₀Rapid (station_rapid_add (station_rapid_add he he)
        (stationMarkTested_rapid_comp hN hζRapid))
  refine B.launchNetworkWith (w := w) (S := S) (V := V) (I := I) (hI := hI) (hτ := hτ)
    F.base hLift hRadius five hC k E hN hs hCount (fun j => (hCounts j).1) hδ hδRapid hε
      (stationPilotDesign design O hO C) κ (fun I => StationInstallationPrices I) ?_
  filter_upwards [pulses,accessScale,hN.eventually arrays,hN.eventually plans,hN.eventually frames,
      hN.eventually (tableCap Z C hCpos)] with j pulseAt accessAt arrayAt planAt frameAt tableAt
  let q := k j
  obtain ⟨hLevel,hStart,hRowLo,hRowHi,hColLo,hColHi⟩ := hCounts j
  obtain ⟨M₂,X,hVaryRow,hVary,hBounds,hTails,hReserve⟩ := arrayAt q hRowHi hColHi
  let A := X.slots
  have hRows : (A.layout.rows:ℝ) ≤ M₀*N j := by
    change (X.slots.layout.rows:ℝ) ≤ _
    rw [X.rows,stationCosinePeriod]
    push_cast
    linarith only [hRowHi,mul_le_mul_of_nonneg_right hρ₀ (Nat.cast_nonneg (N j) (α := ℝ))]
  have hCols := hColHi.trans (mul_le_mul_of_nonneg_right hγ₀ (sq_nonneg _))
  have rowBound (θ : P.box) := (hBounds θ).1
  have portBound (θ : P.box) := (hBounds θ).2
  obtain ⟨t₀,ht,low,high,hLow,hHigh,dates,bands,hFinish,hReady,axes,hCompact,hAxes,grid⟩ := planAt
  obtain ⟨Z₀⟩ := stationAzimuth_basis modes
  have hContains (i : ℕ) (hi : a/2*N j ≤ (i:ℝ)) (hi' : (i:ℝ) ≤ D*N j) :=
    bands.dataContains i ((mul_le_mul_of_nonneg_right hLow (Nat.cast_nonneg _)).trans hi)
      (hi'.trans (mul_le_mul_of_nonneg_right hHigh (Nat.cast_nonneg _)))
  obtain ⟨hRate,frameScale⟩ := frameAt
  have frameData := frameScale q hRowHi hColHi A Z₀ a ha.1 bands.dataBand (fun θ => by
    obtain ⟨⟨_,hDegree⟩,hList⟩ := hTails θ _ hContains
    exact ⟨rowBound θ,portBound θ,(hList Z₀).1,(hList Z₀).2,hDegree⟩)
  have accessL := accessAt A (E j) five hLevel hRowLo hColLo hRows hCols rowBound portBound
    hVaryRow hVary hCompact hAxes
  have hGapAt : 1 + stationVacuumFactor R₀ ≤ (2*(q.level:ℝ)+1)*κ₀/2 := by
    change _ ≤ (2*((k j).level:ℝ)+1)*κ₀/2
    rw [hLevel]
    exact hGap
  have hRateAt : stationPhysicalWriterRate R₀ q.level ≤ M₀ := by
    change stationPhysicalWriterRate R₀ (k j).level ≤ _
    rw [hLevel]
    exact hWriterRate
  have heW := mul_pos (by norm_num : (0:ℝ) < 2) (hη (N j))
  obtain ⟨ε₀,hε₀,tolerances⟩ := tableAt M₂ X rowBound portBound hGR hMR hGapAt
    (hRateAt.trans (hCscale.trans hScale)) _ heW
  obtain ⟨tol,hTol,hTolW,hTolSq,hTolK⟩ :=
    launchWriterSlack (hη (N j)) hK hε₀ hκ₀ M₂.grid.scale
  obtain ⟨ξT,hξT,atTolerance⟩ := tolerances tol hTol hTolW hTolSq
  obtain ⟨hScaled,_,hσ,hσTime,hσDate,h,hR₀,hPulse,hWPulse,hRPulse,hRBound⟩ := pulseAt
  let σ := stationWriterWidth q b/2
  have hwidth : let r := q.s*b/((N j:ℝ)*q.m)
      r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time := by
    intro r
    have he : 2*σ = r := by dsimp only [r,σ,stationWriterWidth]; ring
    have hr : 0 ≤ r := he ▸ (mul_pos zero_lt_two hσ).le
    exact ⟨he.symm ▸ div_le_self hr hC,he.symm ▸ le_mul_of_one_le_left hr hC,hPulse,hσTime⟩
  filter_upwards [accessL,eventually_gt_atTop (0:ℝ)] with L atL hL
  obtain ⟨ξA,hξA,accessTable⟩ := atL hL
  obtain ⟨g,hg⟩ := menus.launches M₂.grid.scale X _ (lt_min hξT hξA)
  obtain ⟨W,hWrite,readers⟩ :=
    atTolerance (E j) hL hCpos g (fun θ i s => (hg θ i s).1)
      (fun θ i s => launchGraph_relax (hg θ i s).2.2 (min_le_left _ _)) hwidth hσ hσDate
  obtain ⟨projection,writerFrames,pilotFrames⟩ := frameData L hL
  have wf (β : P.box) :=
    writerFrames (W β) (hWrite β).1 hTolK (hWrite β).2.1
  have hWriter (β : P.box) := (hWrite β).1.le.trans hRate
  have writerData (β : P.box) : Module.finrank ℂ (W β).flagIncoming.idle.E = 1 ∧
      ∃ Q : WriterAdmission.FreeCharge (W β), Q.total.nonnegative := by
    obtain ⟨sources,hclear,Y,hc,ref,Q,hscale,hw,_⟩ := (hWrite β).2.2
    rw [hw]
    exact ⟨stationCalibratedWriter_idle_finrank A (E j) β hL Y sh sectors basis hx hCpos
      hwidth sources hclear _ hc Q hscale,
      stationCalibratedWriter_charge A (E j) β hL Y sh sectors basis hx hCpos
        hwidth sources hclear _ hc Q hscale⟩
  have hδA : δ₀ j ≤ δ j := le_add_of_nonneg_right (add_nonneg heW.le (hζ _).le)
  have hδW : 2*η (N j) ≤ δ j :=
    (le_add_of_nonneg_right (hζ _).le).trans (le_add_of_nonneg_left (hδ₀ j))
  have hδP : ζ (N j) ≤ δ j :=
    (le_add_of_nonneg_left heW.le).trans (le_add_of_nonneg_left (hδ₀ j))
  have supply (disk : Fin 5) :
      ∃ (T : PilotPlan w P (N j) L C) (get : Reader w S A T),
        T.disk = disk ∧ (∀ i, Disjoint bands.dataBand.band (T.bands i).band) ∧
        T.localizationError ≤ δ j ∧ get.approximationError ≤ δ j ∧
        T.h₀ = pilotChosenPulse ∧ T.design = stationPilotDesign design O hO C ∧
        Calibrated S T (ε (N j)) ∧
        (∀ i, T.K i = κ i * frequency (N j) i ∧ (T.arms i 0).sample = pilotRegisterSample) ∧
        (∀ M r, r ∈ T.records → ∀ i, predictedBattery get (W (T.estimate r)) M r i) ∧
        Module.finrank ℂ get.flagIncoming.idle.E = 1 ∧
        (∃ Q : ReaderAdmission.FreeCharge get, Q.total.nonnegative) ∧
        (∀ σ₀ base, MeanBound σ₀ x.D.energy base → PilotPrice T σ₀ base) ∧
        ∀ β : P.box, MarkAccess (W β) (δ j) ∧
          ∀ decode : TripleDecoders get (E j),
          (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
          OnTrial get (W β) decode (δ j) ∧
          ∀ ρ, ∃ σ₀, Reduced (atPilot T (W β)) ρ σ₀ ∧
            PilotPrice T σ₀ (stateMean (W β).field x.D.energy) ∧ Accuracy T β σ₀ ∧
            ∀ mask, T.disk ∈ mask → get.placementLoss β mask σ₀ ≤ δ j := by
    obtain ⟨rim,rows,hRim,hGra,hPlan⟩ := grid L hL disk
    let pred := pilotChosenPrediction S rim rows
    let table := pilotChosenPlanTable S rim rows ht (hζ (N j)).le
    let T := table.plan
    obtain ⟨hPilotAxes,hNorm,hSite,packets,cal,sec,hMesh,hLower,hLower'⟩ := hPlan
    have hSample (i r) : (T.arms i r).sample = pilotRegisterSample :=
      (pilotChosenPlan_sample S rim rows ht (hζ (N j)).le i r).1
    have hRimPred (i : Fin 6) (hi : i.val < 2) (u : ↥pred.grid) (β : P.box) :
        Flight P table.disk (pred.arms i u.val) (N j) C β (table.sites i u) := by
      rw [show pred.arms i u.val = (rows i u).arm from pilotChosenPrediction_arm S rim rows i u]
      exact hRim i hi u β
    have hGraPred (i : Fin 6) (hi : 2 ≤ i.val) (u : ↥pred.grid) (β : P.box)
        (hβ : dist β.val u.val.val ≤ radius/N j) :
        Flight P table.disk (pred.arms i u.val) (N j) C β (table.sites i u) := by
      rw [show pred.arms i u.val = (rows i u).arm from pilotChosenPrediction_arm S rim rows i u]
      exact hGra i hi u β hβ
    have hOffset (i : Fin 6) (hi : i.val < 2) (r : Record) :
        stationRimOffset (T.arms i r) pilotChosenPulse_train (T.design.offset i) := by
      have ha : T.arms i r = (pilotChosenPredictedRow S rim rows i r).arm :=
        (pilotChosenPlan_row S rim rows ht (hζ (N j)).le i r).1
      rw [ha]
      exact (pilotChosenPredictedRow S rim rows i r).rimOffset hi
    have reserved := hReserve T hFinish
    obtain ⟨Dref,e₀,he₀,bound,hCell,hReadWidth,hReadPulse,hReadTol,hAllow,hPrice,hBattery,hRead⟩ :=
      readers T reserved hClear hScaled (fun r _ i => menus.leaves X T r i) hRPulse
    let get := stationCalibratedReader Dref W sh sectors basis hx hL e₀ he₀ bound
    have hGetErr : get.approximationError = tol := hReadTol
    refine ⟨T,get,rfl,bands.pilotApart,hδP,hGetErr.le.trans (hTolW.trans hδW),rfl,rfl,cal,
      fun i => ⟨rfl,hSample i 0⟩,hBattery,
      stationCalibratedReader_idle_finrank Dref W sh sectors basis hx hL e₀ he₀ bound,
      stationCalibratedReader_charge Dref W sh sectors basis hx hL e₀ he₀ bound,
      priceAt C hIn T hL M₂.grid.scale rfl rfl (fun _ => rfl) hOffset packets,?_⟩
    intro β
    obtain ⟨sources,hclear,Y,hc,ref,Q,hscale,hw,hGapW,hAxis,hSynthesis,hGraph⟩ := (hWrite β).2.2
    have hwσ : (W β).σ = σ := by rw [hw]; rfl
    have hAxesW (i s) :
        ((W β).sources i s).axis = dilate L ((S [(P.z β.val,2*(W β).σ)]).direct (g β i s)) := by
      rw [hw]
      exact hAxis i s
    have hPulseW : StationPulseBounds (W β).h (W β).σ M₀ := by
      rw [hw]
      exact hWPulse
    have hPulseR : StationPulseBounds Dref.h Dref.σ M₀ := by
      rw [hReadPulse,hReadWidth]
      exact hRBound
    have hPriceR : e₀ ≤ M₀*N j*q.cols/b := by
      rw [hPrice,hLevel]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hReaderRate (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) B.spans.1.le
    have hReserved : StationReservedGeometry T Dref.cell a₀ d₀ (b/24) := hCell.symm ▸ reserved
    have hBand (i r β) : returnedBand S T i r β := by
      obtain ⟨_,_,_,h,_⟩ := cal
      exact (h i r).2.2.1 β
    obtain ⟨readerFrame,bumpFrame⟩ := pilotFrames T bands.pilotApart
    have hAccessTable := accessTable table hRimPred hGraPred rfl rfl table.plan_authorized
      dates.ready_pos (fun _ => rfl) hSample bands sec cal hMesh hLower hLower' hNorm hSite
      packets le_rfl hPilotAxes hOffset Z₀ bands.dataBand.band bands.pilotApart a ha.1 β
      (projection β) (fun i r _ _ _ _ _ hSite => bumpFrame le_rfl hBand packets β i r hSite)
      W Dref Y hwidth sources hclear _ hc Q hscale e₀ he₀ bound hw hWriter
      (hReadTol.le.trans (hTolW.trans hRate)) g
      (fun θ i s => ⟨launchGraph_relax (hg θ i s).2.2 (min_le_right _ _),(hg θ i s).2.1⟩)
      hAxesW (fun r hr i j s => ((hRead r hr i).2.1 j s).1) hPulseW hPulseR
      (fun i => (wf β).2 i β)
      (fun r hr i => readerFrame Dref (hReadTol.le.trans hTolW) r hr i β)
      rfl (hReady q (hCount j).1) hReadWidth
      (fun i => (hGapW i).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRateAt (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) B.spans.1.le)))
      hPriceR (fun r _ => hAllow r) hReserved (by linarith only [hClear,ha₀]) hScaled
    refine hAccessTable ?_ ?_ ?_ ?_ (fun r hr i => (hRead r hr i).2.2) _ hδA
    · rw [hCell]
      exact fun r hr i => (hRead r hr i).1
    · rw [hCell]
      exact fun r hr i j s => ((hRead r hr i).2.1 j s).2
    · rw [hw]
      exact hSynthesis
    · rw [hw]
      exact hGraph
  choose pilot get plate apart loc readError pulseEq designEq calibrated sample battery idle
    readerPrices incoming trials using supply
  obtain ⟨U,ports,writes,hPilots,reads,hWriteErr,hReadErr,sound,accuracy⟩ :=
    space C hSpace A (E j) five hStart (hCount j).1.2.2.2.2 hRows hCols portBound W pilot plate
      bands.dataBand bands.dataDegrees apart (fun β => (wf β).1) get battery
      (fun β => (writerData β).1) idle (δ j)
      (fun β => (trials 0 β).1) (fun disk β => (trials disk β).2)
  refine ⟨U,stationTablePrices U ports writes hPilots reads (fun β => (writerData β).2)
    readerPrices incoming,?_,?_,sound,?_⟩
  · intro β
    rw [hWriteErr,(hWrite β).1]
    exact hδW
  · intro disk
    rw [hReadErr,hPilots]
    exact ⟨readError disk,loc disk⟩
  · intro disk T
    have eq : T = pilot disk := congrFun hPilots disk
    refine ⟨eq.symm ▸ pulseEq disk,eq.symm ▸ designEq disk,eq.symm ▸ calibrated disk,?_,
      accuracy disk⟩
    rw [eq]
    exact sample disk

end QG.Scalar.Measurements.Stations
