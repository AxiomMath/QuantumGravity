import QG.Scalar.Measurements.Survey.Rim.PilotInstalledGrazingGrid
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledRimGrid
import QG.Scalar.Measurements.Survey.Rim.PilotInstalledSchedule
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

/-! The six installed pilot arms on a common schedule and band register. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Boson.Labels QG.Canonical
open QG.Canonical.Stations QG.Canonical.PilotSettings QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (frequency levels)
open scoped Classical InnerProductSpace Interval Topology

set_option autoImplicit false

set_option maxHeartbeats 4000000

open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

/-- Choose the carriers before the packet bound and install both grids with
one compact set of axes and a common rapid error. -/
theorem SeedBox.installedGrids
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (J : SeedPilotAnnulus B) (cutoff : ContDiffBump (0 : Space3)) (hCut : cutoff.rOut < J.lo)
    (shear : Shear c) (sector : Sectors x.H) (white : WhiteBasis)
    (boundary : x.θ.boundary = shear.boundary sector white)
    {δ radius η l U₀ : ℝ} (hδ : 0 < δ) (hB : 0 < radius) (hη : 0 < η)
    (hAperture : 2*δ ≤ 1/16) (hl : 0 < l) (hU : l < U₀) (K₀ carrierFloor : ℝ) :
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ (κ : Fin 6 → ℝ) (M : ℝ), 1 ≤ M ∧ (∀ i, carrierFloor < κ i ∧ 1 ≤ κ i ∧ κ i ≤ M) ∧
    ∀ lower : ℝ, ∃ R ≥ (1:ℝ), lower ≤ R ∧ ∃ D : Design, D.depth = 1 ∧ D.grazingSine = 1 ∧
    (∀ i, D.rimX i = 1) ∧ (∀ i, D.bump i = D.bump 0) ∧
    (∀ i, (2*J.M)*D.width i ≤ D.depth/16) ∧
    (∀ i, D.width i ≤ 1/(1024*(|J.M|+1))) ∧
    (∀ t, |D.saturation t| ≤ D.saturationRadius+1) ∧
    2*(K₀*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ D.saturationRadius-1 ∧
    let α := (J.lo/J.hi*D.grazingSine)/2
    let U := J.hi/J.lo*D.grazingSine + α
    ∃ a > (0:ℝ), ∃ cost : Fin 6 → PilotGrazingInstalledCosts, ∃ Cgram Agram O : Fin 6 → ℝ,
    ∃ hO : ∀ i, 0 ≤ O i, ∃ err : ℕ → ℝ, (∀ N, 0 < err N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) err ∧
    ∃ low high : ℝ, 0 < low ∧ low ≤ l ∧ U₀ ≤ high ∧
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T/2 ∧ t₁ < P.time ∧ t₁ ≤ b/24 ∧
    ∀ t₀ ∈ Ioc 0 t₁, ∃ Cmin ≥ R, ∀ C ≥ Cmin, ∀ᶠ N : ℕ in atTop,
      let ε := (N:ℝ)^(-(1/4):ℝ)
      let d := δ*ε^4
      let K := fun i => κ i * frequency N i
      (∀ i, 1 ≤ K i ∧ frequency N i ≤ K i) ∧
      (∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val → M⁻¹ ≤ K i/K j ∧ K i/K j ≤ M) ∧
      ∃ (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C) (Z : PilotChosenBands N C low high 2 K M),
        A.finish ≤ b/24 ∧ (∀ k : Scale N, Adequate k C → 3*(stationWriterWidth k b/2) ≤ A.ready) ∧
        (∀ i : Fin 6, 2 ≤ i.val → ∀ s, bumpDates (D.endBump N i) (pilotChosenGrazingDate t₀ i s) ⊆
          Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)) ∧
      ∀ (rim : P.box), ∃ y p : P.box → Fin 5 → ℝ → Space3,
      (∀ θ disk, let Y := y θ disk; let q := p θ disk
        ScalarModel.Stations.ray (B.D θ.val).g 0 t₀ Y q ∧
        b - ‖Y 0‖ = D.depth/N ∧ ‖q 0‖ = 1 ∧
        1 - (⟪Y 0,q 0⟫_ℝ/‖Y 0‖)^(2:ℕ) = D.grazingSine^(2:ℕ)/N ∧
        (∀ t ∈ Icc 0 t₀, ‖Y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖q t‖ ∧ ‖q t‖ ≤ 2 ∧
          D.depth/(2*N) ≤ (B.F θ.val).radius t - ‖Y t‖ ∧
          (B.F θ.val).radius t - ‖Y t‖ ≤ 2*D.depth/N ∧ ⟪Y t,q t⟫_ℝ < 0)) ∧
      ∃ axes : Set Amp, IsCompact (ampLp '' axes) ∧ (∀ g ∈ axes, Amplitude g) ∧
      ∀ L > (0:ℝ), ∀ disk : Fin 5,
      (∀ i : Fin 6, i.val < 2 → ∀ θ : P.box,
        ∃ row : PilotChosenGridArm w L A Z disk (err N) i θ,
          row.arm.axis row.arm.start ∈ axes ∧ normAmp (row.arm.axis row.arm.start) ≤ R ∧
          (∀ β : P.box, Flight P disk row.arm N C β row.site) ∧
          ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
            ‖p‖ = K i ∧ ⟪y,p⟫_ℝ = 0 ∧
            ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
              (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
              row.site = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (K i) hAnn)) y p) ∧
      ∀ i : Fin 6, 2 ≤ i.val → ∀ θ ∈ pilotGrid N rim,
      ∀ f : Amp, Amplitude (toAmp c f) → normAmp (toAmp c f) ≤ R →
        let Y := y θ disk
        let q := fun t => K i • p θ disk t
        let u := D.endBump N i
        let date := pilotChosenGrazingDate t₀ i
        let rawBand := grazingOddAnnulus (K i*ε^(2:ℕ)) (J.lo*α) ((J.hi+(1:ℝ))*U)
        ∃ (row : PilotChosenGridArm w L A Z disk (err N) i θ) (E : Bool → BumpFrame w),
          row.site = .grazing Y q u date E ∧
          (∀ β : P.box, dist β.val θ.val ≤ a/N → Flight P disk row.arm N C β row.site) ∧
          (∀ side j, (E side).q (K i) j ∈ axes ∧ (E side).p (K i) j ∈ axes) ∧
          ∀ side : Bool,
            let z := Y (date side)
            let v := q (date side)
            ∃ input : PilotGrazingReciprocalInput cutoff N δ (κ i) radius J.lo J.hi α U
              (Cgram i) (Agram i) ε z v,
              PilotGrazingInstalledBank (cost i) N C L (K i) d (C*levels N i (K i)) ε (err N) z v
                rawBand (Z.bands i) input.tensor (E side) ∧
              (E side).coefficients = pilotGrazingFlightCoefficients S θ (E side) (K i) f := by
  intro P χrim
  have hb : 0 < b := B.spans.1
  have hHi : 0 < J.hi := hb.trans J.rim.2
  let grazingLow := J.lo*(J.lo/J.hi/2)
  let grazingHigh := 2*((J.hi+1)*(J.hi/J.lo+J.lo/J.hi/2))
  let low := min l (min (J.lo/4) (grazingLow/4))
  let high := max U₀ (max (2*b+1) (grazingHigh+1))
  have hGrazingLow : 0 < grazingLow :=
    mul_pos J.posRadius (div_pos (div_pos J.posRadius hHi) zero_lt_two)
  have hLowPos : 0 < low :=
    lt_min hl (lt_min (div_pos J.posRadius (by norm_num)) (div_pos hGrazingLow (by norm_num)))
  have hLowData : low ≤ l := min_le_left _ _
  have hHighData : U₀ ≤ high := le_max_left _ _
  have hLowRim : low < J.lo/2 :=
    ((min_le_right l _).trans (min_le_left _ _)).trans_lt (by linarith [J.posRadius])
  have hHighRim : 2*b < high :=
    (lt_add_one (2*b)).trans_le ((le_max_left _ _).trans (le_max_right U₀ _))
  have hLowGrazing : low < grazingLow/2 :=
    ((min_le_right l _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hHighGrazing : grazingHigh < high :=
    (lt_add_one grazingHigh).trans_le ((le_max_right _ _).trans (le_max_right U₀ _))
  obtain ⟨κ, M, hM, hκ, schedule⟩ :=
    pilotInstalledSchedule hLowPos (hLowData.trans_lt (hU.trans_le hHighData)) hb carrierFloor
  have hκOne (i : Fin 6) : 1 ≤ κ i := (hκ i).2.1
  have hκPos (i : Fin 6) : 0 < κ i := zero_lt_one.trans_le (hκOne i)
  refine ⟨κ, M, hM, hκ, ?_⟩
  intro lower
  obtain ⟨R, hR, hLower, D, hDepth, hSine, hRimX, hBump, hWidth, hNarrow, hSat, hBudget,
    rimErr, hRimErr, hRimRapid, rimEventually⟩ :=
    J.installedRimGrid (w := w) hτ V hI κ hκPos hLowRim hHighRim K₀ lower
  obtain ⟨a, ha, cost, Cgram, Agram, O, hO, grazingCap, _, grazingErr, hGrazingErr, hGrazingRapid,
    tGrazing, hGrazingTime, hHalfTime, hPriorTime, grazingEventually⟩ :=
    B.installedGrazingGrid (w := w) hτ V hI hF hLift hRadius J D cutoff hCut
      shear sector white boundary κ hκOne hδ hB hη (zero_le_one.trans hR)
      (by simpa only [hDepth] using hAperture) hWidth
      (by simpa only [hSine, mul_one, grazingLow] using hLowGrazing)
      (by simpa only [hSine, mul_one, grazingHigh] using hHighGrazing)
  let err (N : ℕ) := rimErr N + grazingErr N
  have hErr (N : ℕ) : 0 < err N := add_pos (hRimErr N) (hGrazingErr N)
  have hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) err :=
    station_rapid_add (N := id) hRimRapid hGrazingRapid
  let t₁ := min tGrazing (b/24)
  have hTimeGrazing : t₁ ≤ tGrazing := min_le_left _ _
  have hTimeWriter : t₁ ≤ b/24 := min_le_right _ _
  refine ⟨R, hR, hLower, D, hDepth, hSine, hRimX, hBump, hWidth, hNarrow, hSat, hBudget,
    a, ha, cost, Cgram, Agram, O, hO, err, hErr, hRapid, low, high, hLowPos, hLowData, hHighData,
    t₁, lt_min hGrazingTime (div_pos hb (by norm_num)), hTimeGrazing.trans hHalfTime,
    hTimeGrazing.trans_lt hPriorTime, hTimeWriter, ?_⟩
  intro t₀ ht₀
  obtain ⟨scheduleCap, _, scheduleEventually⟩ := schedule D ht₀.1 (ht₀.2.trans hTimeWriter)
  let Cmin := max R (max (3*D.depth/b) (max grazingCap scheduleCap))
  refine ⟨Cmin, le_max_left _ _, ?_⟩
  intro C hC
  simp only [Cmin, max_le_iff] at hC
  obtain ⟨_, hRimCap, hGrazingCap, hScheduleCap⟩ := hC
  have hT₀ : t₀ ≤ J.T/2 := ht₀.2.trans (hTimeGrazing.trans hHalfTime)
  filter_upwards [scheduleEventually C hScheduleCap, rimEventually,
      grazingEventually t₀ ⟨ht₀.1, ht₀.2.trans hTimeGrazing⟩]
    with N scheduleAt rimAt grazingAt
  intro ε d K
  obtain ⟨hCarrier, hRatio, Z, scheduleAtOffsets⟩ := scheduleAt
  obtain ⟨A, hFinish, hWriter, hBumpInside⟩ := scheduleAtOffsets O hO
  refine ⟨hCarrier, hRatio, A, Z, hFinish, hWriter, hBumpInside, ?_⟩
  intro rim
  obtain ⟨y, p, hRays, grazingAxes, hGrazingCompact, hGrazingAmp, grazingRows⟩ := grazingAt rim
  have hRimErrAt : rimErr N ≤ err N := le_add_of_nonneg_right (hGrazingErr N).le
  have hGrazingErrAt : grazingErr N ≤ err N := le_add_of_nonneg_left (hRimErr N).le
  obtain ⟨rimAxes, hRimFinite, hRimAmp, rimRows⟩ :=
    rimAt hT₀ ((div_le_iff₀ hb).mp hRimCap) hRimErrAt A Z
  refine ⟨y, p, hRays, rimAxes ∪ grazingAxes, ?_, ?_, ?_⟩
  · rw [image_union]
    exact (hRimFinite.image ampLp).isCompact.union hGrazingCompact
  · rintro g (hg | hg)
    · exact (hRimAmp g hg).1
    · exact hGrazingAmp g hg
  · intro L hL disk
    constructor
    · intro i hi θ
      obtain ⟨row, hAxis, hFlight, hSite⟩ := rimRows L hL disk i hi θ
      exact ⟨row, Or.inl hAxis, (hRimAmp _ hAxis).2, hFlight, hSite⟩
    · intro i hi θ hθ f hf hNorm
      obtain ⟨row, E, hSite, hFlight, hAxes, hBanks⟩ :=
        grazingRows hGrazingCap hGrazingErrAt A Z L hL disk i hi θ hθ f hf hNorm
      refine ⟨row, E, hSite, hFlight, ?_, hBanks⟩
      intro side j
      exact ⟨Or.inr (hAxes side j).1, Or.inr (hAxes side j).2⟩

end QG.Scalar.Measurements.Stations
