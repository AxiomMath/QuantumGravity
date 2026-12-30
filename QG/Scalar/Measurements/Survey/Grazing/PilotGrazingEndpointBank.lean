import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalPredicted
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementSupport
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPlacementScheduled
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingEndpointInstall

/-! The installed reciprocal banks at the two scheduled grazing endpoints. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Boson.Labels Canonical.Stations Canonical.StationSources Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency levels)
open QG.Scalar.Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private pilotGrazingCubeSupport_norm from QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Attach the original endpoint window to the installed bank as soon as
the arm supplies its local drive and the already prescribed register. -/
theorem PilotGrazingInstalledBank.endpointWindow
    {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b modes}
    {W : PilotGrazingInstalledCosts} {N : ℕ} {C L K d ε err : ℝ} {rawBand band : Annulus}
    {T : ι → TT} {E : BumpFrame w}
    (prediction : P.box) (disk : Fin 5) (y p : ℝ → Space3) (u : ℝ → ℝ) (date : ℝ)
    (a : Arm w L) (bank : PilotGrazingInstalledBank W N C L K d (C*a.P) ε err
      (y date) (p date) rawBand band T E)
    (hd : 0 < d) (hRadius : 2*d < C/(N:ℝ))
    (hDate : date ∈ Icc a.start a.stop) (hDates : bumpDates u date ⊆ Icc a.start a.stop)
    (hDrive : ∀ t ∈ bumpDates u date, a.cut t = E.cut ∧
      a.axis t ∈ Submodule.span ℝ (range (E.q K) ∪ range (E.p K)) ∧
      a.axis t = PilotSettings.synthesis (E.q K) (E.p K) (E.coefficients t) ∧
      linearCut E.frame (E.coefficients t) (C*a.P) E.cut (E.cut * a.generator t * E.cut))
    (hFit : StationPlacement.fits (P.D prediction.val) (P.D prediction.val).domain
      (Ioc 0 (P.D prediction.val).rim) (P.disks disk) (C*b/N) (bumpDates u date)
      (fun _ => grazingDilatedSupport pilotGrazingCubeSupport (y date) d)) :
    EndpointWindow P disk N C K err a prediction y p u date E band := by
  apply literalGrazing_endpointWindow_of_compactBank a prediction disk y p u date E band
    hDate hDates bank.size bank.dilation hDrive bank.number
    (fun _ h => pilotGrazingCubeSupport_norm h) ?_ bank.support hFit bank.frequency bank.angular
  rwa [abs_of_pos hd,mul_comm]

private theorem pilotGrazingEndpoint_carrier_eq (N : ℕ) (hN : 0 < N) (i : Fin 6)
    (hi : 2 ≤ i.val) (κ : ℝ) :
    κ*(((N:ℝ)^(-(1/4):ℝ))^9)⁻¹ = κ*frequency N i := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [frequency,ite_eq_right (not_lt_of_ge hi),← Real.rpow_mul_natCast hn.le,← Real.rpow_neg hn.le]
  norm_num

private theorem pilotGrazingEndpoint_angularScale (N : ℕ) (hN : 0 < N) (i : Fin 6)
    (hi : 2 ≤ i.val) (κ : ℝ) :
    (κ*frequency N i)/Real.sqrt N = κ*(N:ℝ)^(7/4:ℝ) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [frequency,ite_eq_right (not_lt_of_ge hi),mul_div_assoc,Real.sqrt_eq_rpow,← Real.rpow_sub hn]
  norm_num

/-- The reciprocal banks apply to either endpoint of a supplied predicted ray. -/
theorem SeedBox.pilot_givenGrazingEndpointBanks
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (S : StationaryEnergy c) (_hLift : e.lift = S.lift) (_hRadius : e.radius ≤ S.radius)
    (J : SeedPilotAnnulus B) (D : Design) (cutoff : ContDiffBump (0 : Space3)) (hCut : cutoff.rOut < J.lo)
    (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
    (boundary : x.θ.boundary = shear.boundary sector white)
    (κ : Fin 6 → ℝ) (i : Fin 6) (hi : 2 ≤ i.val) (hκ : 0 < κ i)
    {δ radius η low high : ℝ} (hδ : 0 < δ) (hB : 0 < radius) (hη : 0 < η)
    (hAperture : 2*δ ≤ D.depth/16) (hWidth : (2*J.M)*D.width i ≤ D.depth/16)
    (hLow : low < (J.lo*((J.lo/J.hi*D.grazingSine)/2))/2)
    (hHigh : 2*((J.hi+1)*(J.hi/J.lo*D.grazingSine+(J.lo/J.hi*D.grazingSine)/2)) < high) :
    let P := B.prior hτ V I hI
    let α := (J.lo/J.hi*D.grazingSine)/2
    let U := J.hi/J.lo*D.grazingSine + α
    ∃ a > 0, ∃ W : PilotGrazingInstalledCosts, ∃ Cgram Agram : ℝ, ∃ err : ℕ → ℝ,
      (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
      ∀ᶠ N : ℕ in atTop,
        let ε := (N:ℝ)^(-(1/4):ℝ)
        let d := δ*ε^4
        let K := (κ i)*(ε^9)⁻¹
        let rawBand := grazingOddAnnulus (K*ε^2) (J.lo*α) ((J.hi+1)*U)
        K = (κ i)*frequency N i ∧
        ∀ {L C separation M : ℝ}, 0 < L → 3*D.depth ≤ C*b →
          (radius+η)*δ ≤ C → 2*δ < C → pilotGrazingInstalledRankCap radius δ (κ i) ≤ C →
        ∀ {t₀ : ℝ}, t₀ ∈ Ioc 0 (J.T/2) → t₀ < P.time →
        ∀ (schedule : PilotChosenSchedule D κ N t₀ C)
          (bands : PilotChosenBands N C low high separation (fun j => κ j*frequency N j) M)
          (θ : P.box) (disk : Fin 5),
        ∀ y p : ℝ → Space3,
          ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ y p →
          y 0 = (b - D.depth/N) • (P.disks disk).center → b - ‖y 0‖ = D.depth/N → ‖p 0‖ = K →
          1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = D.grazingSine^2/N →
          StationPlacement.direction (y 0) = (P.disks disk).center →
          (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ K/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2*K ∧
            D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖y t‖ ∧ (B.F θ.val).radius t - ‖y t‖ ≤ 2*D.depth/N ∧
            ⟪y t,p t⟫_ℝ < 0 ∧
            ball (StationPlacement.direction (y t)) ((P.disks disk).radius/2) ⊆ (P.disks disk).region) →
          ∀ side : Bool,
          let date := pilotChosenGrazingDate t₀ i side
          let dates := bumpDates (D.endBump N i) date
          let z := y date
          let q := p date
          let Y := grazingDilatedSupport pilotGrazingCubeSupport z d
          let Slots := pilotGrazingReciprocalSites d K radius q
          let m := Fintype.card (Slots × Bool)
          ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U Cgram Agram ε z q,
            IsCompact Y ∧ date ∈ Icc (schedule.start i) (schedule.stop i) ∧
            dates ⊆ Icc (schedule.start i) (schedule.stop i) ∧ 2*d < C/(N:ℝ) ∧
            StationPlacement.fits (P.D θ.val) (P.D θ.val).domain (Ioc 0 (P.D θ.val).rim) (P.disks disk)
              (C*b/N) dates (fun _ => Y) ∧
            (∀ β : P.box, dist β.val θ.val ≤ a/N →
              StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim) (P.disks disk)
                (C*b/N) dates (fun _ => Y) ∧
              StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim) (P.disks disk)
                (C*b/N) dates (fun _ => Y)) ∧
            ∃ (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H),
              ∀ coeff : ℝ → Fin m → Bool → ℝ,
                PilotGrazingInstalledBank W N C L K d (C*levels N i K) ε (err N) z q rawBand (bands.bands i)
                  input.tensor (⟨m,G,frame,cut,coeff⟩ : BumpFrame w) := by
  intro P α U
  have hLo : 0 < J.lo := J.posRadius
  have hHi : 0 < J.hi := hLo.trans (J.rim.1.trans J.rim.2)
  have hSine := D.grazingSinePositive
  have hα : 0 < α := by dsimp only [α]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hμ : 0 < J.lo*α := mul_pos hLo hα
  have hTop : 0 ≤ (J.hi+1)*U := by positivity
  have hμU : J.lo*α/2 ≤ 2*((J.hi+1)*U) := by
    have hr : J.lo ≤ J.hi+1 := by linarith [J.rim.1,J.rim.2]
    have ha : α ≤ U := le_add_of_nonneg_left (by positivity : 0 ≤ J.hi/J.lo*D.grazingSine)
    have h := mul_le_mul hr ha hα.le (by positivity : 0 ≤ J.hi+1)
    linarith
  obtain ⟨W,Cgram,Agram,err,hErr,hRapid,install⟩ :=
    eventually_pilotGrazing_installedBank c cutoff hδ hκ hB hLo hHi hα hU.le hη
  have reciprocal := J.eventually_grazingReciprocalInput cutoff hCut Cgram Agram hδ hκ hB hSine
  obtain ⟨a,ha,placement⟩ := J.scheduled_endpointFits hτ V hI D
  let Q (N : ℕ) := (κ i)*(N:ℝ)^(7/4:ℝ)
  have hGrow : Tendsto Q atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hκ
  have hMarginLo : 0 < J.lo*α/2-low := sub_pos.mpr hLow
  have hMarginHi : 0 < high-2*((J.hi+1)*U) := sub_pos.mpr hHigh
  refine ⟨a,ha,W,Cgram,Agram,err,hErr,hRapid,?_⟩
  filter_upwards [install,reciprocal,placement,eventually_gt_atTop (0:ℕ),
    hGrow.eventually_ge_atTop (4/(J.lo*α)),hGrow.eventually_ge_atTop (1/(J.lo*α/2-low)),
    hGrow.eventually_ge_atTop (1/(high-2*((J.hi+1)*U)))] with N mount select fit hN hLarge hLower hUpper
  intro ε d K rawBand
  have hKe : K = (κ i)*frequency N i := pilotGrazingEndpoint_carrier_eq N hN i hi (κ i)
  refine ⟨hKe,?_⟩
  intro L C separation M hL hDepth hCover hBox hRank t₀ ht₀ hPrior schedule bands θ disk
    y p ray _ _ launch sine _ bounds
  have hTime : t₀ ≤ J.T := ht₀.2.trans (half_lt_self J.posTime).le
  have hBasic (t : ℝ) (ht : t ∈ Icc 0 t₀) :
      ‖y t‖ ∈ Ioo J.lo J.hi ∧ K/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2*K := by
    obtain ⟨hAnn,hLo,hHi,_⟩ := bounds t ht
    exact ⟨hAnn,hLo,hHi⟩
  have hInput := select θ.val θ.property ht₀.1.le hTime ray launch sine hBasic
  have hKn : K/Real.sqrt N = Q N := by
    rw [hKe]
    exact pilotGrazingEndpoint_angularScale N hN i hi (κ i)
  have hBand : rawBand.band ⊆ (bands.bands i).band := by
    have hRaw : K*ε^2 = ((κ i)*frequency N i)/Real.sqrt N := by
      rw [pilotGrazingWidth_sqrt N hN,← div_eq_mul_inv,hKe]
    change (grazingOddAnnulus (K*ε^2) (J.lo*α) ((J.hi+1)*U)).band ⊆ _
    rw [hRaw]
    apply pilotGrazing_registeredOddBand_subset bands i hi hN hμ hTop hμU
    · rw [← hKe,hKn]
      have hh := (div_le_iff₀ hμ).mp hLarge
      linarith
    · rw [← hKe,hKn]
      simpa only [mul_comm (J.lo*α/2-low)] using (div_le_iff₀ hMarginLo).mp hLower
    · rw [← hKe,hKn]
      simpa only [mul_comm (high-2*((J.hi+1)*U))] using (div_le_iff₀ hMarginHi).mp hUpper
  have hAnn (t : ℝ) (ht : t ∈ Icc 0 t₀) := (bounds t ht).1
  have hDates (side : Bool) : pilotChosenGrazingDate t₀ i side ∈ Icc 0 t₀ := by
    have h := schedule.dateInside i hi side
    exact ⟨(schedule.ready_pos.trans (schedule.ready_lt_start i)).le.trans h.1,
      h.2.trans ((schedule.stop_lt_finish i).trans schedule.finish_lt).le⟩
  let Y (side : Bool) := grazingDilatedSupport pilotGrazingCubeSupport (y (pilotChosenGrazingDate t₀ i side)) d
  have I₀ := hInput _ (hDates false)
  have hd : 0 < d := I₀.d_pos
  have hdN : d = δ/(N:ℝ) := I₀.d_eq
  have hScale : |d| * 2 ≤ D.depth/(16*(N:ℝ)) := by
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    rw [abs_of_pos hd,hdN,div_mul_eq_mul_div,mul_comm δ 2,← div_div]
    exact div_le_div_of_nonneg_right hAperture hN'.le
  have hRbox : 2*d < C/(N:ℝ) := by
    have hNN : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    rw [hdN,← mul_div_assoc]
    exact div_lt_div_of_pos_right hBox hNN
  have hCompact := J.scheduled_support_close θ.property hN schedule
    hTime hi ray hAnn pilotGrazingCubeSupport_compact
    (fun _ h => pilotGrazingCubeSupport_norm h) hWidth hScale
  have hFit β hβ := fit ht₀.2 hDepth schedule θ β disk hβ i hi y Y (fun side => (hCompact side).1)
    (fun t ht => by
      obtain ⟨hr,_,_,hl,hu,_,hdir⟩ := bounds t ht
      exact ⟨hr.1.le,hl,hu,hdir⟩)
  intro side date dates z q Y' Slots m
  have hI := hInput date (hDates side)
  have hθ : dist θ.val θ.val ≤ a/(N:ℝ) := by rw [dist_self]; positivity
  exact ⟨hI,(hCompact side).1,schedule.dateInside i hi side,schedule.bumpInside i hi side,hRbox,
    (hFit θ hθ side (hCompact side).2).1,
    fun β hβ => (hFit β hβ side (hCompact side).2).2,
    mount (w := w) shear sector white boundary hL hCover hBox hRank z q (bands.bands i) hBand hI _⟩

/-- Both literal endpoints, on one registered predicted ray, with a single
positive rapid error, fixed installed cuts and the predicted and actual fits. -/
theorem SeedBox.pilot_scheduledGrazingEndpointBanks
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (S : StationaryEnergy c) (hLift : e.lift = S.lift) (hRadius : e.radius ≤ S.radius)
    (J : SeedPilotAnnulus B) (D : Design) (cutoff : ContDiffBump (0 : Space3)) (hCut : cutoff.rOut < J.lo)
    (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
    (boundary : x.θ.boundary = shear.boundary sector white)
    (κ : Fin 6 → ℝ) (i : Fin 6) (hi : 2 ≤ i.val) (hκ : 0 < κ i)
    {δ radius η low high : ℝ} (hδ : 0 < δ) (hB : 0 < radius) (hη : 0 < η)
    (hAperture : 2*δ ≤ D.depth/16) (hWidth : (2*J.M)*D.width i ≤ D.depth/16)
    (hLow : low < (J.lo*((J.lo/J.hi*D.grazingSine)/2))/2)
    (hHigh : 2*((J.hi+1)*(J.hi/J.lo*D.grazingSine+(J.lo/J.hi*D.grazingSine)/2)) < high) :
    let P := B.prior hτ V I hI
    let α := (J.lo/J.hi*D.grazingSine)/2
    let U := J.hi/J.lo*D.grazingSine + α
    ∃ t₀ > 0, t₀ ≤ J.T/2 ∧ t₀ < P.time ∧
    ∃ a > 0, ∃ W : PilotGrazingInstalledCosts, ∃ Cgram Agram : ℝ, ∃ err : ℕ → ℝ,
      (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
      ∀ᶠ N : ℕ in atTop,
        let ε := (N:ℝ)^(-(1/4):ℝ)
        let d := δ*ε^4
        let K := (κ i)*(ε^9)⁻¹
        let rawBand := grazingOddAnnulus (K*ε^2) (J.lo*α) ((J.hi+1)*U)
        K = (κ i)*frequency N i ∧
        ∀ {L C separation M : ℝ}, 0 < L → 3*D.depth ≤ C*b →
          (radius+η)*δ ≤ C → 2*δ < C → pilotGrazingInstalledRankCap radius δ (κ i) ≤ C →
        ∀ (schedule : PilotChosenSchedule D κ N t₀ C)
          (bands : PilotChosenBands N C low high separation (fun j => κ j*frequency N j) M)
          (θ : P.box) (disk : Fin 5),
        ∃ y p : ℝ → Space3,
          ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ y p ∧
          y 0 = (b - D.depth/N) • (P.disks disk).center ∧ b - ‖y 0‖ = D.depth/N ∧ ‖p 0‖ = K ∧
          1-(⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2 = D.grazingSine^2/N ∧
          StationPlacement.direction (y 0) = (P.disks disk).center ∧
          (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ K/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2*K ∧
            D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖y t‖ ∧ (B.F θ.val).radius t - ‖y t‖ ≤ 2*D.depth/N ∧
            ⟪y t,p t⟫_ℝ < 0 ∧
            ball (StationPlacement.direction (y t)) ((P.disks disk).radius/2) ⊆ (P.disks disk).region) ∧
          ∀ side : Bool,
          let date := pilotChosenGrazingDate t₀ i side
          let dates := bumpDates (D.endBump N i) date
          let z := y date
          let q := p date
          let Y := grazingDilatedSupport pilotGrazingCubeSupport z d
          let Slots := pilotGrazingReciprocalSites d K radius q
          let m := Fintype.card (Slots × Bool)
          ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U Cgram Agram ε z q,
            IsCompact Y ∧ date ∈ Icc (schedule.start i) (schedule.stop i) ∧
            dates ⊆ Icc (schedule.start i) (schedule.stop i) ∧ 2*d < C/(N:ℝ) ∧
            StationPlacement.fits (P.D θ.val) (P.D θ.val).domain (Ioc 0 (P.D θ.val).rim) (P.disks disk)
              (C*b/N) dates (fun _ => Y) ∧
            (∀ β : P.box, dist β.val θ.val ≤ a/N →
              StationPlacement.fits (P.D β.val) (P.D β.val).domain (Ioc 0 (P.D β.val).rim) (P.disks disk)
                (C*b/N) dates (fun _ => Y) ∧
              StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim) (P.disks disk)
                (C*b/N) dates (fun _ => Y)) ∧
            ∃ (G : Fin m → TT) (frame : OscFrame w (Fin m)) (cut : Op x.H),
              ∀ coeff : ℝ → Fin m → Bool → ℝ,
                PilotGrazingInstalledBank W N C L K d (C*levels N i K) ε (err N) z q rawBand (bands.bands i)
                  input.tensor (⟨m,G,frame,cut,coeff⟩ : BumpFrame w) := by
  intro P α U
  obtain ⟨a,ha,W,Cgram,Agram,err,hErr,hRapid,given⟩ :=
    B.pilot_givenGrazingEndpointBanks (w := w) hτ V hI S hLift hRadius J D cutoff hCut
      shear sector white boundary κ i hi hκ hδ hB hη hAperture hWidth hLow hHigh
  obtain ⟨t₀,ht₀,hTime,hPrior,predicted⟩ := B.pilot_uniform_predictedRay hτ V hI S hLift hRadius J D
  refine ⟨t₀,ht₀,hTime,hPrior,a,ha,W,Cgram,Agram,err,hErr,hRapid,?_⟩
  filter_upwards [given,predicted,eventually_gt_atTop (0:ℕ)] with N useBank useRay hN
  intro ε d K rawBand
  obtain ⟨hKe,useBank⟩ := useBank
  refine ⟨hKe,?_⟩
  intro L C separation M hL hDepth hCover hBox hRank schedule bands θ disk
  have hK : 0 < K := by
    have hε : 0 < ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    dsimp only [K]
    positivity
  obtain ⟨y,p,ray,start,depth,launch,sine,direction,bounds⟩ := useRay θ disk K hK
  refine ⟨y,p,ray,start,depth,launch,sine,direction,bounds,?_⟩
  exact useBank hL hDepth hCover hBox hRank ⟨ht₀,hTime⟩ hPrior schedule bands θ disk
    y p ray start depth launch sine direction bounds

end QG.Scalar.Measurements.Stations
