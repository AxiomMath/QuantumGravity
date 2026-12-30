import QG.Scalar.Measurements.Stations.Readout.StationFramesHeld
import QG.Scalar.Measurements.Stations.Writing.StationWriterPhysical
import QG.Scalar.Measurements.Stations.Readout.StationReaderPhysical
import QG.Scalar.Measurements.Stations.Cells.StationColumnRegular

/-! Build the literal calibrated writer and reader from the fitted compact tables. -/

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

open private stationColumn_sum from QG.Scalar.Measurements.Stations.Cells.StationColumnRegular

/-- One correction tolerance works for both programmes before their compact
sources are chosen, with the original calibration of each battery. -/
theorem stationFittedTables {c : Constants} {x : Realized c} {e : Canonical.Background x}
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
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) ε₀, ε^2 ≤ κ*N →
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
      ∃ (X : OscFrame w k.Ports) (hc : corrected b L ε ideal raw (axis X))
        (ref : Apparatus x)
        (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z θ.val) L (2*σ) X (groupAt k j none)))
        (hscale : ∀ j, let scale := (N:ℝ)*k.m/(b*k.s)
          let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
          scale/C ≤ gap ∧ gap ≤ C*scale),
        let W := stationCalibratedWriter A E θ hL X a sectors basis hx hC hwidth sources hclear ε hc Q hscale
        W.approximationError = ε ∧ ∀ j, stationBeforeMean (Q j) - stationAfterMean (Q j) ≤
          stationPhysicalWriterRate R k.level * N * k.m / (k.s*b)) ∧
    ∀ (W : ∀ θ, Writer w S P A E θ L C), (∀ θ, (W θ).approximationError ≤ ε) →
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
  obtain ⟨dFrame,hdFrame,hFrames⟩ := stationFramesHeld hF w a sectors basis hx hτ
  obtain ⟨dWrite,hdWrite,MWrite,hMWrite,hWrite⟩ :=
    stationWriter_physicalKept w hF a sectors basis hx
  obtain ⟨dRead,hdRead,MRead,hMRead,hRead⟩ :=
    stationReader_physicalKept w hF a sectors basis hx
  let d := min dFrame (min dWrite dRead)
  let M := max MWrite MRead
  have hM : 0 < M := hMWrite.trans_le (le_max_left _ _)
  refine ⟨d,lt_min hdFrame (lt_min hdWrite hdRead),M,hM,fun G hG => ?_⟩
  obtain ⟨κ,hκ,hInstall⟩ := hFrames G hG
  refine ⟨κ,hκ,?_⟩
  intro χ hχ b p B hSize H Cinv V I hI P hFamily N k A hRows m R hm hGR hMR hLevel
  have hSeedFrame (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dFrame :=
    (hSize θ hθ).trans_le (min_le_left _ _)
  have hSeedWrite (θ : P.box) : xNorm 6 (energyData c (P.z θ.val)) ≤ dWrite :=
    (hSize θ.val θ.property).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSeedRead (θ : P.box) : xNorm 6 (energyData c (P.z θ.val)) ≤ dRead :=
    (hSize θ.val θ.property).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨εWrite,hεWrite,hWriter⟩ := hWrite A hG.le hGR
  obtain ⟨εRead,hεRead,hReader⟩ := hRead A hG.le hGR
  let ε₀ := min 1 (min εWrite εRead)
  refine ⟨ε₀,lt_min zero_lt_one (lt_min hεWrite hεRead),?_⟩
  intro ε hε hFloor
  have hε₁ : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hεW : ε ≤ εWrite := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεD : ε ≤ εRead := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η,hη,hηε,hFrame⟩ :=
    hInstall B hSeedFrame V I hI A hRows hm hM.le hMR hε.1 hε₁ hFloor
  refine ⟨η,hη,hηε,?_⟩
  intro C₅ E L C hL hC hCap ω
  obtain ⟨hWriterFrame,hReaderFrame⟩ := hFrame hL
  constructor
  · intro θ σ h hwidth sources hclear ideal raw g hError hSynthesis hGraph
    have hσ := hwidth.2.2.1.1
    have ht : 2*σ ∈ Icc 0 P.time :=
      ⟨by positivity, by linarith only [hσ,hwidth.2.2.2]⟩
    have hSmooth (i : AxisIndex k.Ports) : SmoothEnergy (toEnergy c (g i)) :=
      stationColumn_sum _ _ (fun r => stationCompactAxis_regular hF θ (hFamily θ)
        hL ht (sources ((r,i.1.1.2),i.1.2) i.2))
    obtain ⟨X,hX,hEnergy⟩ :=
      hWriterFrame θ ht sources hError hSmooth hSynthesis hGraph
    have hWriterEnergy (i : AxisIndex k.Ports) :
        let q := stationColumnEnergy L X i
        c.hbar*κ*ω ≤ normAmp q^2 ∧ MWrite*(normAmp q*xNorm 1 q) ≤ (R*ω)^2 := by
      intro q
      exact ⟨(hEnergy i).1, (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg 1 q))).trans (hEnergy i).2⟩
    obtain ⟨W,_,_,_,_,hErr,_,_,hBattery,_,_,ref,Q,_,hScale,hCal,_⟩ :=
      hWriter E θ hL hCap hLevel hwidth (hRows θ) (hFamily θ) (hSeedWrite θ)
        sources hclear X hεW hX hWriterEnergy
    subst W
    exact ⟨X,hX,ref,Q,hScale,hErr,hBattery⟩
  · intro W hWriteError T σ h hp cell date sources hPlace hDate hLeaves hFits ideal raw hError hSynthesis
    have hTime (r : Record) (i : QG.Canonical.StationRows.Group k A.layout.rows) :
        date r i ∈ Icc 0 P.time := Ioo_subset_Icc_self (hDate r i)
    obtain ⟨frame,hPad,hCorrect,hEnergy⟩ := hReaderFrame T date σ sources
      (fun r _ i => hTime r i) hError (fun r hr i => ⟨fun j =>
        stationCompactAxis_regular hF (T.estimate r) (hFamily (T.estimate r)) hL (hTime r i)
          (sources r i j.1 j.2), hSynthesis r hr i⟩)
    let D := stationReaderReference A T a sectors basis hx hF hFamily hL
      hp cell date hPlace hDate (fun _ _ => true) frame hPad sources ε hLeaves hFits hCorrect
    have hReaderEnergy (r : Record) (hr : r ∈ T.records)
        (i : QG.Canonical.StationRows.Group k A.layout.rows) (j : AxisIndex ↥(A.layout.group i)) :
        let q := stationColumnEnergy L (D.frame r i) (j.1.val,j.2)
        MRead*(normAmp q*xNorm 1 q) ≤ (R*ω)^2 := by
      intro q
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg 1 q))).trans (hEnergy r hr i j)
    obtain ⟨D',hApart,hDDate,hDFrame,hDAllow,hDσ,hDh,hDCell,hDε,hDSources,hBattery,
      hDiagonal,hIdle,hStock,hPredicted,e₀,he₀,hBound,hCal,hRate⟩ :=
      hReader D W hL hεD (fun θ => (hWriteError θ).trans hεD)
        hFamily hSeedRead hRows hReaderEnergy
    subst D'
    exact ⟨D,e₀,he₀,hBound,rfl,rfl,rfl,rfl,rfl,HEq.rfl,fun _ _ => rfl,hRate,hPredicted⟩

end QG.Scalar.Measurements.Stations
