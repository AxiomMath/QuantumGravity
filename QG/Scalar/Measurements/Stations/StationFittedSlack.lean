import QG.Scalar.Measurements.Stations.Readout.StationFittedTables

/-! The fitted writer allows extra published error while retaining the tighter correction. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical QG.Canonical.Null QG.Canonical.Stations
open QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record groupAt)
open QG.Scalar.Geometry
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 3072

private theorem stationFittedSlack_axisError_mono {b L ε eW : ℝ} {f g : Amp}
    (h : axisError b L ε f g) (hSlack : ε ≤ eW) : axisError b L eW f g :=
  ⟨h.1, h.2.1.trans hSlack, h.2.2.1, h.2.2.2.trans hSlack⟩

private theorem stationFittedSlack_corrected_mono {ι : Type} [Fintype ι]
    {b L ε eW : ℝ} {ideal raw installed : AxisIndex ι → Amp}
    (h : corrected b L ε ideal raw installed) (hSlack : ε ≤ eW) :
    corrected b L eW ideal raw installed := by
  obtain ⟨hε, hAxes, B, hNorm, hSkew, hInstalled⟩ := h
  refine ⟨hε.trans_le hSlack, fun j => ?_, B, hNorm.trans hSlack, hSkew, hInstalled⟩
  obtain ⟨hIdeal, hRaw, hRawError, hInstalledError⟩ := hAxes j
  exact ⟨hIdeal, hRaw, stationFittedSlack_axisError_mono hRawError hSlack,
    stationFittedSlack_axisError_mono hInstalledError hSlack⟩

theorem stationFittedSlack {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (w : Field x) (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ G > (0:ℝ), ∃ κ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {H : Harmonics} {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ {N : ℕ} {k : Scale N} (A : Slots P k),
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) →
    ∀ {m R : ℝ}, 0 ≤ m → G < R → M*(2*m)^2 ≤ R^2 →
    1 + stationVacuumFactor R ≤ (2*(k.level:ℝ)+1)*κ/2 →
    ∀ eW > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) ε₀, ε ≤ eW → ε^2 ≤ κ*N →
    ∃ η > (0:ℝ), η ≤ ε ∧ ∀ {C₅ : Encoder} (E : Code k C₅) {L C : ℝ} (hL : 0 < L) (hC : 0 < C),
    stationPhysicalWriterRate R k.level ≤ C →
    let ω := (N:ℝ)/b
    (∀ (θ : P.box) {σ : ℝ} {h : ℝ → ℝ},
      ∀ (hwidth : let r := k.s*b/((N:ℝ)*k.m)
        r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
        (sources : A.layout.Ports → Bool → StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ)
        (hclear : ∀ i s, StationLaunchClearance (sources i s)),
      let ideal := fun i : AxisIndex k.Ports => held S P θ L (2*σ) (A.sample θ i.1 i.2)
      let raw := fun i : AxisIndex k.Ports => A.layout.selected (fun j => (sources j i.2).axis) i.1
      let g := fun j => dilate L⁻¹ (raw j)
      (∀ i, axisError b L η (raw i) (ideal i)) →
      stationSynthesisBound g m →
      (∀ v : AxisIndex k.Ports → ℝ, let q := toEnergy c (∑ i, v i • g i)
        ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ i, (v i)^2)) →
      ∃ (X : OscFrame w k.Ports) (hc' : corrected b L eW ideal raw (axis X))
        (ref : Apparatus x)
        (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z θ.val) L (2*σ) X (groupAt k j none)))
        (hscale : ∀ j, let scale := (N:ℝ)*k.m/(b*k.s)
          let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
          scale/C ≤ gap ∧ gap ≤ C*scale),
        let W := stationCalibratedWriter A E θ hL X a sectors basis hx hC hwidth sources hclear eW hc' Q hscale
        W.approximationError = eW ∧ corrected b L ε ideal raw (axis X) ∧ ∀ j, stationBeforeMean (Q j) - stationAfterMean (Q j) ≤
          stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
    ∀ (W : ∀ θ, Writer w S P A E θ L C), (∀ θ, corrected b L ε (W θ).ideal
      (fun i => A.layout.selected (fun j => ((W θ).sources j i.2).axis) i.1) (axis (W θ).T)) →
    ∀ (T : PilotPlan w P N L C) {σ : ℝ} {h : ℝ → ℝ}, pulse h σ →
    ∀ (cell : Fin A.layout.rows → StationPlacement.Cell)
      (date : Record → QG.Canonical.StationRows.Group k A.layout.rows → ℝ) (sources : RowSources A S T date σ),
    reserved cell date σ T → (∀ r i, date r i ∈ Set.Ioo 0 P.time) →
    (∀ r ∈ T.records, ∀ i, rowLeaves A T cell r i) →
    (∀ r ∈ T.records, ∀ (i : QG.Canonical.StationRows.Group k A.layout.rows) j s,
      let d := P.D (T.estimate r).val
      StationPlacement.fits d d.domain (StationPlacement.hits d (cell i.2.2)) (P.disks i.2.1)
        (C*b/N) (Set.Icc (date r i-σ) (date r i+σ)) (sources r i j s).footprint) →
      let ideal := fun r i (j : AxisIndex ↥(A.layout.group i)) =>
        held S P (T.estimate r) L (date r i) (A.rowSample (T.estimate r) j.1 j.2)
      let raw := fun r i (j : AxisIndex ↥(A.layout.group i)) => (sources r i j.1 j.2).axis
      (∀ r ∈ T.records, ∀ i j, axisError b L η (raw r i j) (ideal r i j)) →
      (∀ r ∈ T.records, ∀ i, let g := fun j => dilate L⁻¹ (raw r i j)
        stationSynthesisBound g m ∧
        ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, v j • g j)
          ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    ∃ (D : Reader w S A T) (e₀ : ℝ) (he₀ : 0 ≤ e₀)
      (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
      D.date = date ∧ D.cell = cell ∧ D.σ = σ ∧ D.h = h ∧ D.approximationError = ε ∧
      HEq D.sources sources ∧ (∀ r i, D.allow r i = true) ∧
      e₀ = stationPhysicalReaderRate R k.level * N * k.cols / b ∧
      ∀ M r, r ∈ T.records → ∀ i,
        predictedBattery (stationCalibratedReader D W a sectors basis hx hL e₀ he₀ bound) (W (T.estimate r)) M r i := by
  obtain ⟨d, hd, M, hM, hTables⟩ := stationFittedTables hF w a sectors basis hx hτ
  refine ⟨d, hd, M, hM, fun G hG => ?_⟩
  obtain ⟨κ, hκ, hFit⟩ := hTables G hG
  refine ⟨κ, hκ, ?_⟩
  intro χ hχ b p B hSize H Cinv V I hI P hFamily N k A hRows m R hm hGR hMR hLevel eW _
  obtain ⟨ε₀, hε₀, hAt⟩ := hFit B hSize V I hI hFamily A hRows hm hGR hMR hLevel
  refine ⟨ε₀, hε₀, fun ε hε hSlack hFloor => ?_⟩
  obtain ⟨η, hη, hηε, hSuppliers⟩ := hAt ε hε hFloor
  refine ⟨η, hη, hηε, ?_⟩
  intro C₅ E L C hL hC hCap ω
  obtain ⟨hWriter, hReader⟩ := hSuppliers E hL hC hCap
  constructor
  · intro θ σ h hwidth sources hclear ideal raw g hError hSynthesis hGraph
    obtain ⟨X, hc, ref, Q, hScale, _, hRate⟩ :=
      hWriter θ hwidth sources hclear hError hSynthesis hGraph
    exact ⟨X, stationFittedSlack_corrected_mono hc hSlack, ref, Q, hScale, rfl, hc, hRate⟩
  · intro W hW T σ h hp cell date sources hPlace hDate hLeaves hFits ideal raw hError hSynthesis
    let Wε (θ : P.box) : Writer w S P A E θ L C :=
      { W θ with approximationError := ε, installed := hW θ }
    have hWε (θ : P.box) : (Wε θ).approximationError ≤ ε := le_rfl
    obtain ⟨D, e₀, he₀, hBound, hd, hc, hσ, hh, hεD, hSources, hAllow, hRate, _⟩ :=
      hReader Wε hWε T hp cell date sources hPlace hDate hLeaves hFits hError hSynthesis
    have hBoundW : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀ :=
      hBound
    exact ⟨D, e₀, he₀, hBoundW, hd, hc, hσ, hh, hεD, hSources, hAllow, hRate,
      stationCalibratedReader_predicted D W a sectors basis hx hL e₀ he₀ hBoundW⟩

end QG.Scalar.Measurements.Stations
