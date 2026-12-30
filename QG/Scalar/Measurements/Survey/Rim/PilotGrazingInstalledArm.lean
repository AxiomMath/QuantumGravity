import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEndpointBank
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPoweredBanks
import QG.Scalar.Measurements.Survey.Rim.PilotAngularWiden
import QG.Scalar.Measurements.Survey.Rim.StationPilotCap

/-! The literal registered grazing arm on the two supplied endpoint banks. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Boson.Labels Canonical.Stations Canonical.StationSources Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (frequency levels)
open QG.Scalar.Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

open private frequencyTail_mono angularTail_mono from QG.Scalar.Measurements.Survey.Rim.PilotAngularWiden

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Changing grazing offsets preserves all fields of the chosen schedule. -/
private def grazingScheduleBase {D : Design} {κ O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i}
    {N : ℕ} {t₀ C : ℝ} (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C) :
    PilotChosenSchedule D κ N t₀ C where
  ready := A.ready
  finish := A.finish
  start := A.start
  stop := A.stop
  ready_eq := A.ready_eq
  ready_pos := A.ready_pos
  finish_pos := A.finish_pos
  finish_lt := A.finish_lt
  ready_lt_start := A.ready_lt_start
  stop_lt_finish := A.stop_lt_finish
  forward := A.forward
  ordered := A.ordered
  rimStartFactor_pos := A.rimStartFactor_pos
  rimStart := A.rimStart
  rimStop := A.rimStop
  grazingStart := A.grazingStart
  grazingStop := A.grazingStop
  dateGap := A.dateGap
  dateInside := A.dateInside
  bumpInside := A.bumpInside
  bumpApart := A.bumpApart
  constant_pos := A.constant_pos
  rimFactor := A.rimFactor
  width := A.width
  depth := A.depth
  sine := A.sine

/-- Only the registered frequency and angular tests depend on the row tolerance. -/
private theorem PilotGrazingInstalledBank.widen
    {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {W : PilotGrazingInstalledCosts} {N : ℕ} {C L K d cap ε err ξ : ℝ} {z p : Space3}
    {rawBand band : Annulus} {G : ι → TT} {E : BumpFrame w}
    (bank : PilotGrazingInstalledBank W N C L K d cap ε err z p rawBand band G E)
    (hξ : err ≤ ξ) : PilotGrazingInstalledBank W N C L K d cap ε ξ z p rawBand band G E :=
  { bank with
    frequency := fun j => ⟨frequencyTail_mono hξ (bank.frequency j).1,
      frequencyTail_mono hξ (bank.frequency j).2⟩
    angular := fun j => ⟨angularTail_mono hξ (bank.angular j).1,
      angularTail_mono hξ (bank.angular j).2⟩ }

/-- Install the two banks along the supplied ray on the registered arm,
retaining the reciprocal inputs and the powered coefficient paths. -/
theorem SeedBox.pilot_installedGrazingArm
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
        2 ≤ C → ∀ {ξ : ℝ}, err N ≤ ξ → ∀ {O : Fin 6 → ℝ} {hO : ∀ j, 0 ≤ O j},
        ∀ (schedule : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C)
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
          ∀ (S₀ : History → Tangent) (f : Amp),
          let u := D.endBump N i
          let date := pilotChosenGrazingDate t₀ i
          (∀ side : Bool, ∀ {ι : Type} (G : ι → TT) (E : BumpFrame w),
            PilotGrazingInstalledBank W N C L K d (C*levels N i K) ε ξ (y (date side)) (p (date side))
              rawBand (bands.bands i) G E →
            ∀ t ∈ bumpDates u (date side),
              ContDiffAt ℝ 1 (pilotGrazingFlightCoefficients S₀ θ E K f) t ∧
              2*‖grazingQuadratureVector (pilotGrazingFlightCoefficients S₀ θ E K f t)‖ ≤ O i) →
          ∃ (row : PilotChosenGridArm w L schedule bands disk ξ i θ) (E : Bool → BumpFrame w),
            row.launch = (y 0,p 0) ∧ row.site = .grazing y p u date E ∧
            (∀ β : P.box, dist β.val θ.val ≤ a/N → Flight P disk row.arm N C β row.site) ∧
            ∀ side : Bool,
              let z := y (date side)
              let q := p (date side)
              ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U Cgram Agram ε z q,
                PilotGrazingInstalledBank W N C L K d (C*levels N i K) ε ξ z q
                  rawBand (bands.bands i) input.tensor (E side) ∧
                (E side).coefficients = pilotGrazingFlightCoefficients S₀ θ (E side) K f := by
  intro P α U
  obtain ⟨a, ha, W, Cgram, Agram, err, hErr, hRapid, given⟩ :=
    B.pilot_givenGrazingEndpointBanks (w := w) hτ V hI S _hLift _hRadius J D cutoff hCut
      shear sector white boundary κ i hi hκ hδ hB hη hAperture hWidth hLow hHigh
  refine ⟨a, ha, W, Cgram, Agram, err, hErr, hRapid, given.mono ?_⟩
  intro N banks ε d K rawBand
  obtain ⟨hKe, banks⟩ := banks
  change K = κ i*frequency N i at hKe
  refine ⟨hKe, ?_⟩
  intro L C separation M hL hDepthCap hCover hBox hRank t₀ ht₀ hPrior hC ξ hξ O hO
    schedule bands θ disk y p hRay hStart hDepth hLaunch hSine hDirection hBounds S₀ f u date regular
  have endpoints := banks hL hDepthCap hCover hBox hRank ht₀ hPrior (grazingScheduleBase schedule)
    bands θ disk y p hRay hStart hDepth hLaunch hSine hDirection hBounds
  dsimp only at endpoints
  choose input _ _ _ _ hPred hActual frames using endpoints
  choose G frame cut hBank using frames
  let E (side : Bool) := pilotGrazingPoweredEndpoint S₀ θ K f (G side) (frame side) (cut side)
  have bank (side : Bool) : PilotGrazingInstalledBank W N C L K d (C*levels N i K) ε ξ
      (y (date side)) (p (date side)) rawBand (bands.bands i) (input side).tensor (E side) :=
    (hBank side (E side).coefficients).widen hξ
  have hCoeff (side : Bool) : (E side).coefficients =
      pilotGrazingFlightCoefficients S₀ θ (E side) K f := rfl
  have hStop : schedule.stop i ≤ t₀ := ((schedule.stop_lt_finish i).trans schedule.finish_lt).le
  have hRayStop : ScalarModel.Stations.ray (P.D θ.val).g 0 (schedule.stop i) y p :=
    fun t ht => hRay t ⟨ht.1, ht.2.trans hStop⟩
  have hInward : ⟪y 0,p 0⟫_ℝ < 0 := (hBounds 0 ⟨le_rfl, ht₀.1.le⟩).2.2.2.2.2.1
  have hDisk : ∃ ρ > (0:ℝ), ∀ t ∈ Icc (schedule.start i) (schedule.stop i),
      K/C ≤ ‖p t‖ ∧ ‖p t‖ ≤ C*K ∧
      ball (StationPlacement.direction (y t)) ρ ⊆ (P.disks disk).region := by
    refine ⟨(P.disks disk).radius/2, ?_, ?_⟩
    · change 0 < (1/4:ℝ)/2
      norm_num
    · intro t ht
      have hTime : t ∈ Icc 0 t₀ :=
        ⟨(schedule.ready_pos.trans (schedule.ready_lt_start i)).le.trans ht.1, ht.2.trans hStop⟩
      obtain ⟨_, hLo, hHi, _, _, _, hRegion⟩ := hBounds t hTime
      have hK : 0 ≤ K := zero_le_one.trans (input false).K_ge
      exact ⟨(div_le_div_of_nonneg_left hK (by norm_num) hC).trans hLo,
        hHi.trans (mul_le_mul_of_nonneg_right hC hK), hRegion⟩
  have hTails side j :
      tensorSite ((E side).tensor j) ⊆ ball (y (date side)) (C/N) ∧
      frequencyTail ξ (pairedCarriers (p (date side)) (C*K/N)) ((E side).q K j) ∧
      frequencyTail ξ (pairedCarriers (p (date side)) (C*K/N)) ((E side).p K j) ∧
      angularTail modes ξ (bands.bands i) ((E side).q K j) ∧
      angularTail modes ξ (bands.bands i) ((E side).p K j) ∧
      StationPlacement.fits (P.D θ.val) (P.D θ.val).domain (Ioc 0 (P.D θ.val).rim)
        (P.disks disk) (C*b/N) (bumpDates u (date side)) (fun _ => tensorSite ((E side).tensor j)) := by
    obtain ⟨ρ, hρ, hFit⟩ := hPred side
    have hb := bank side
    exact ⟨hb.ball j, (hb.frequency j).1, (hb.frequency j).2, (hb.angular j).1, (hb.angular j).2,
      ρ, hρ, fun t ht => ⟨(hFit t ht).1, (hb.support j).trans (hFit t ht).2⟩⟩
  have hOffset (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side)) :
      2*‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤
        (stationPilotDesign D O hO C).offset i := by
    rw [hCoeff side]
    have h := mul_le_mul_of_nonneg_right (regular side _ _ (bank side) t ht).2 (Real.sqrt_nonneg C)
    simpa only [stationPilotDesign, ite_eq_right (not_lt_of_ge hi)] using
      h.trans (le_add_of_nonneg_left (D.offsetPositive i).le)
  have built := exists_pilotChosenGrazingGridArm schedule bands disk hL i hi θ y p E hRayStop
    hDepth (by simpa only [← hKe] using hLaunch) hInward (by
      simp only [← hKe]
      exact hSine)
    (by simpa only [← hKe] using hDisk) (fun side => (bank side).size)
    (fun side => by simpa only [← hKe] using (bank side).dilation)
    (by
      simp only [← hKe]
      exact hTails)
    (fun side => (E side).coefficients) (fun _ _ _ => rfl)
    (fun side t ht => by rw [hCoeff side]; exact (regular side _ _ (bank side) t ht).1) hOffset
  obtain ⟨row, hRowLaunch, hRowSite⟩ := built
  have hCutEq (side : Bool) : pilotEndpointNumberCut (E side) (C*levels N i (κ i*frequency N i)) = E side := by
    rw [← hKe]
    cases hE : E side with
    | mk n ts osc cut path =>
      have hc := (bank side).spectral_cut
      rw [hE] at hc
      simp only [pilotEndpointNumberCut]
      rw [← hc]
  have hFrames : (fun side => pilotEndpointNumberCut (E side) (C*levels N i (κ i*frequency N i))) =
      E := funext hCutEq
  change row.site = .grazing y p u date _ at hRowSite
  rw [hFrames] at hRowSite
  have hSite : row.site = .grazing y p u date E := hRowSite
  refine ⟨row, E, hRowLaunch, hSite, ?_, fun side => ⟨input side, bank side, hCoeff side⟩⟩
  intro β hβ
  rw [hSite]
  intro side j
  obtain ⟨ρ, hρ, hFit⟩ := (hActual side β hβ).2
  exact ⟨ρ, hρ, fun t ht => ⟨(hFit t ht).1, ((bank side).support j).trans (hFit t ht).2⟩⟩

end QG.Scalar.Measurements.Stations
