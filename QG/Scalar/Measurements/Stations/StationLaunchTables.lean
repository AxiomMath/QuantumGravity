import QG.Scalar.Measurements.Stations.Optics.StationLaunchRows
import QG.Scalar.Measurements.Stations.Optics.StationLaunchBounds
import QG.Scalar.Measurements.Stations.StationFittedSlack
import QG.Scalar.Measurements.Stations.Readout.StationReservedScale

/-! Calibrated writer and reader tables on the physical launch rows. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical QG.Canonical.Null QG.Canonical.Stations
open QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 3072

private theorem launchTables_fits_mono
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} {D : Canonical.Null.Diamond e b z}
    {U : Set Four} {R : Set ℝ} {O : Disk} {width width' : ℝ}
    {dates : Set ℝ} {K : StationPlacement.Footprint} (hWidth : width ≤ width')
    (h : StationPlacement.fits D U R O width dates K) :
    StationPlacement.fits D U R O width' dates K := by
  obtain ⟨ε, hε, hFit⟩ := h
  refine ⟨ε, hε, fun t ht => ⟨(hFit t ht).1, ?_⟩⟩
  intro y hy
  obtain ⟨hDomain, hNonzero, hDisk, r, hr, hDist⟩ := (hFit t ht).2 hy
  exact ⟨hDomain, hNonzero, hDisk, r, hr, hDist.trans hWidth⟩

theorem stationLaunchTables {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius) (htime : e.time ≤ F.time)
    (w : Field x) (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ G > (0:ℝ), ∃ κ > (0:ℝ), ∃ m ≥ (1:ℝ),
    ∀ {j : ℕ} (Z : ∀ l, StationAngularCutoff (P.disks l) j) (C : ℝ), 0 < C →
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {l v u D K ε₁ : ℝ} {W₀ : ℕ → ℝ}
      (M₁ : StationAngularMenu Z l v u D K W₀ ε₁ k)
      {f : P.box → StationPlacement.Cell → Bool → ℝ → ℝ} {d' w₀ E₀ : ℝ}
      (X : StationPhysicalArray P f d' w₀ E₀ M₁.menu),
    let A := X.slots
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) →
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.sample θ i s))) →
    ∀ {R : ℝ}, G < R → M*(2*m)^2 ≤ R^2 →
    1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
    stationPhysicalWriterRate R k.level ≤ C →
    ∀ eW > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) ε₀, ε ≤ eW → ε^2 ≤ κ*N →
    ∃ ξ > (0:ℝ), ∀ {C₅ : Encoder} (E : Code k C₅) {L : ℝ} (hL : 0 < L) (hC : 0 < C)
      (g : P.box → A.layout.Ports → Bool → Amp),
    (∀ θ i s, StationLaunchOrigin (P.D θ.val) (X.cell i.1.1) (M₁.menu.test i.2.2 (i.1.2,i.2.1)) N (g θ i s)) →
    (∀ θ i s, StationLaunchGraph c ξ (g θ i s) ((P.right θ.val θ.property).f (A.rowSample θ i s))) →
    let ω := (N:ℝ)/b
    ∀ {σ : ℝ} {h : ℝ → ℝ} (hwidth : let r := k.s*b/((N:ℝ)*k.m)
        r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time), 0 < σ → 3*σ ≤ b/24 →
    ∃ W : ∀ θ, Writer w S P A E θ L C,
    (∀ θ, (W θ).approximationError = eW ∧ corrected b L ε (W θ).ideal
      (fun i => A.layout.selected (fun j => ((W θ).sources j i.2).axis) i.1) (axis (W θ).T) ∧
      ∃ (sources : A.layout.Ports → Bool → StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
        (hclear : ∀ i s, StationLaunchClearance (sources i s))
        (Y : OscFrame w k.Ports)
        (hc : corrected b L eW (fun i => held S P θ L (2*σ) (A.sample θ i.1 i.2))
          (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis Y))
        (ref : Apparatus x)
        (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z θ.val) L (2*σ) Y (groupAt k j none)))
        (hscale : ∀ j, let scale := (N:ℝ)*k.m/(b*k.s)
          let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
          scale/C ≤ gap ∧ gap ≤ C*scale),
        W θ = stationCalibratedWriter A E θ hL Y sh sectors basis hx hC hwidth sources hclear eW hc Q hscale ∧
        (∀ j, stationBeforeMean (Q j) - stationAfterMean (Q j) ≤ stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
        (∀ i s, (sources i s).axis = dilate L ((S [(P.z θ.val,2*σ)]).direct (g θ i s))) ∧
        let u := fun j : AxisIndex k.Ports => dilate L⁻¹ (A.layout.selected (fun i => (sources i j.2).axis) j.1)
        stationSynthesisBound u m ∧
        ∀ v : AxisIndex k.Ports → ℝ, let q := toEnergy c (∑ i, v i • u i)
          ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ i, (v i)^2)) ∧
    ∀ (T : PilotPlan w P N L C) {a d₀ : ℝ}, StationReservedGeometry T X.cell a d₀ (b/24) →
      8*(a+4) ≤ C → 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d₀ →
      (∀ r ∈ T.records, ∀ i, rowLeaves A T X.cell r i) →
      ∀ {hR : ℝ → ℝ}, pulse hR (stationReaderWidth k b/2) →
      ∃ (D : Reader w S A T) (e₀ : ℝ) (he₀ : 0 ≤ e₀)
        (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
        D.cell = X.cell ∧ D.σ = stationReaderWidth k b/2 ∧ D.h = hR ∧ D.approximationError = ε ∧
        (∀ r i, D.allow r i = true) ∧ e₀ = stationPhysicalReaderRate R k.level * N * k.cols / b ∧
        (∀ M r, r ∈ T.records → ∀ i,
          predictedBattery (stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound) (W (T.estimate r)) M r i) ∧
        ∀ r ∈ T.records, ∀ i,
          let θ := T.estimate r
          let Y := P.D θ.val
          (∃ v : ℝ, StationReservedCentre Y (X.cell i.2.2) v ∧
            D.date r i = StationPlacement.date Y v - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i) ∧
          (∀ j s, (D.sources r i j s).axis = dilate L ((S [(P.z θ.val,D.date r i)]).direct (g θ j.val s)) ∧
            StationPlacement.fits Y Y.domain (StationPlacement.hits Y (X.cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
              (Icc (D.date r i-D.σ) (D.date r i+D.σ)) (D.sources r i j s).footprint) ∧
          let u := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r i j.1 j.2).axis
          stationSynthesisBound u m ∧
          ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, v j • u j)
            ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) := by
  obtain ⟨dRows, hdRows, hRows⟩ := stationLaunchRows F hFlow hLift hRadius htime hτ S
  obtain ⟨dBounds, hdBounds, hBounds⟩ := stationLaunchBounds hF hτ
  obtain ⟨dFit, hdFit, M, hM, hFit⟩ := stationFittedSlack hF w sh sectors basis hx hτ
  refine ⟨min dRows (min dBounds dFit), lt_min hdRows (lt_min hdBounds hdFit), M, hM, ?_⟩
  intro χ hχ b p B hSize Cinv V I hI P hFamily G hG
  have hSizeRows (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dRows :=
    (hSize θ hθ).trans_le (min_le_left _ _)
  have hSizeBounds (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dBounds :=
    (hSize θ hθ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hSizeFit (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dFit :=
    (hSize θ hθ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨κ, hκ, hFitted⟩ := hFit G hG
  obtain ⟨m, hm, hLaunchBounds⟩ := hBounds B hSizeBounds V I hI G hG
  refine ⟨κ, hκ, m, hm, ?_⟩
  intro j Z C hC₀
  have hb := B.spans.1
  have hTime : P.time = τ/2 := rfl
  filter_upwards [hRows B hSizeRows V I hI Z C, eventually_gt_atTop (0 : ℕ),
    eventually_ge_atTop (⌈b⌉₊)] with N hLaunchRows hN hLarge
  have hω : 1 ≤ (N : ℝ)/b := (le_div_iff₀ hb).mpr (by
    simpa only [one_mul] using (Nat.le_ceil b).trans (Nat.cast_le.mpr hLarge))
  intro k l v u D₁ K ε₁ W₀ M₁ f d' w₀ E₀ X A hAxisRows hAxisWriter
    R hGR hMR hLevel hCap eW heW
  obtain ⟨ε₀, hε₀, hAt⟩ := hFitted B hSizeFit V I hI hFamily A hAxisRows
    (zero_le_one.trans hm) hGR hMR hLevel eW heW
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hSlack hFloor
  obtain ⟨η, hη, _, hSuppliers⟩ := hAt ε hε hSlack hFloor
  obtain ⟨ξ, hξ, hBoundsAt⟩ := hLaunchBounds hω hN A hAxisRows hAxisWriter η hη
  refine ⟨ξ, hξ, ?_⟩
  intro C₅ E L hL hC g hOrigin hGraph ω σ h hwidth hσ hEarly
  obtain ⟨hWriterRows, hReaderRows⟩ := hLaunchRows M₁ X g hOrigin (L := L)
  obtain ⟨hWriter, hReader⟩ := hSuppliers E hL hC hCap
  choose sources hClear hAxis using fun θ => hWriterRows θ hσ hEarly hwidth.2.2.2
  have hWriterDate : 2*σ ∈ Icc 0 (τ/2) :=
    ⟨by positivity, by rw [← hTime]; linarith only [hσ, hwidth.2.2.2]⟩
  have hWriterBounds (θ : P.box) :=
    (hBoundsAt θ (2*σ) hWriterDate hL (g θ) (hGraph θ)).1
      (fun i => A.layout.selected (fun j => (sources θ j i.2).axis) i.1)
      (fun i => congrArg (fun a => A.layout.selected a i.1)
        (funext fun j => hAxis θ j i.2))
  choose Y hc ref Q hscale hError hCorrect hRate using
    fun θ => hWriter θ hwidth (sources θ) (hClear θ) (hWriterBounds θ).1
      (hWriterBounds θ).2.1 (hWriterBounds θ).2.2
  let W (θ : P.box) := stationCalibratedWriter A E θ hL (Y θ) sh sectors basis hx
    hC hwidth (sources θ) (hClear θ) eW (hc θ) (Q θ) (hscale θ)
  have hCorrection (θ : P.box) : corrected b L ε (W θ).ideal
      (fun i => A.layout.selected (fun j => ((W θ).sources j i.2).axis) i.1) (axis (W θ).T) :=
    hCorrect θ
  refine ⟨W, fun θ => ⟨hError θ, hCorrection θ, sources θ, hClear θ, Y θ, hc θ,
    ref θ, Q θ, hscale θ, rfl, hRate θ, hAxis θ, (hWriterBounds θ).2⟩, ?_⟩
  intro T a d₀ hGeometry hGap hScale hLeaves hR hp
  obtain ⟨date₀, σr, hσr, hReaderWidth, hReserved, hDates, hCentres, rowSources, hActual⟩ :=
    hReaderRows T hGeometry hGap hScale
  have hσEq : σr = stationReaderWidth k b/2 := by linarith only [hReaderWidth]
  have hp' : pulse hR σr := hσEq.symm ▸ hp
  have hReaderBounds (r : Record) (hr : r ∈ T.records) (i : Canonical.StationRows.Group k A.layout.rows) :=
    (hBoundsAt (T.estimate r) (date₀ r i)
      (by rw [← hTime]; exact Ioo_subset_Icc_self (hDates r i))
      hL (g (T.estimate r)) (hGraph (T.estimate r))).2 i
      (fun j => (rowSources r i j.1 j.2).axis)
      (fun j => (hActual r hr i j.1 j.2).1)
  obtain ⟨D, e₀, he₀, bound, hDate, hCell, hWidth, hh, hApprox, hSource, hAllow, hCharge,
    hBattery⟩ := hReader W hCorrection T hp' X.cell date₀ rowSources hReserved hDates hLeaves
      (fun r hr i j s => launchTables_fits_mono
        (sub_le_self _ (div_nonneg hb.le (Nat.cast_nonneg N))) (hActual r hr i j s).2)
      (fun r hr i => (hReaderBounds r hr i).1) (fun r hr i => (hReaderBounds r hr i).2)
  refine ⟨D, e₀, he₀, bound, hCell, hWidth.trans hσEq, hh, hApprox, hAllow, hCharge, hBattery, ?_⟩
  subst hDate hWidth
  have hSourceEq := eq_of_heq hSource
  rw [hSourceEq]
  exact fun r hr i => ⟨hCentres r hr i, hActual r hr i, (hReaderBounds r hr i).2⟩

end QG.Scalar.Measurements.Stations
