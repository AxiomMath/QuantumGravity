import QG.Scalar.Measurements.Stations.Variation.StationHeldList
import QG.Scalar.Measurements.Stations.Readout.StationFrameCorrectReader
import QG.Scalar.Measurements.Stations.Optics.StationCorrectedEnergy
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.Stations.StationHessianGroups

/-! Install the held writer and reader frames with one correction tolerance. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson
open QG.Canonical.Null QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Geometry
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3072

/-- The held list bounds choose one tolerance before either compact source
family. The corrected writer and reader then meet their physical energy tests. -/
theorem stationFramesHeld {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (w : Field x) (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ G > (0:ℝ), ∃ κ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {H : Harmonics} {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {N : ℕ} {k : Scale N} (A : Slots P k),
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) →
    ∀ {m M R ε : ℝ}, 0 ≤ m → 0 ≤ M → M*(2*m)^2 ≤ R^2 → 0 < ε → ε ≤ 1 → ε^2 ≤ κ*N →
    ∃ η > (0:ℝ), η ≤ ε ∧ ∀ {L : ℝ}, 0 < L →
    let ω := (N:ℝ)/b
    (∀ (θ : P.box) {σ : ℝ}, 2*σ ∈ Set.Icc 0 P.time →
      ∀ sources : A.layout.Ports → Bool → QG.Canonical.StationPlacement.CompactAxis (P.D θ.val) S L (2*σ) σ,
      let ideal := fun i : AxisIndex k.Ports => held S P θ L (2*σ) (A.sample θ i.1 i.2)
      let raw := fun i : AxisIndex k.Ports => A.layout.selected (fun j => (sources j i.2).axis) i.1
      let g := fun j => dilate L⁻¹ (raw j)
      (∀ i, axisError b L η (raw i) (ideal i)) →
      (∀ i, SmoothEnergy (toEnergy c (g i))) → stationSynthesisBound g m →
      (∀ v : AxisIndex k.Ports → ℝ, let q := toEnergy c (∑ i, v i • g i)
        ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ i, (v i)^2)) →
      ∃ X : OscFrame w k.Ports, corrected b L ε ideal raw (axis X) ∧
        ∀ i, let q := stationColumnEnergy L X i
          c.hbar*κ*ω ≤ normAmp q ^ 2 ∧ M * (normAmp q * xNorm 1 q) ≤ (R*ω)^2) ∧
    ∀ {C : ℝ} (T : PilotPlan w P N L C)
      (date : Record → QG.Canonical.StationRows.Group k A.layout.rows → ℝ) (σ : ℝ) (sources : RowSources A S T date σ),
      (∀ r ∈ T.records, ∀ i, date r i ∈ Set.Icc 0 P.time) →
      let ideal := fun r i (j : AxisIndex ↥(A.layout.group i)) =>
        held S P (T.estimate r) L (date r i) (A.rowSample (T.estimate r) j.1 j.2)
      let raw := fun r i (j : AxisIndex ↥(A.layout.group i)) => (sources r i j.1 j.2).axis
      (∀ r ∈ T.records, ∀ i j, axisError b L η (raw r i j) (ideal r i j)) →
      (∀ r ∈ T.records, ∀ i, let g := fun j => dilate L⁻¹ (raw r i j)
        (∀ j, SmoothEnergy (toEnergy c (g j))) ∧ stationSynthesisBound g m ∧
        ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, v j • g j)
          ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
      ∃ D : Record → QG.Canonical.StationRows.Group k A.layout.rows → OscFrame w A.layout.Ports,
        (∀ r ∉ T.records, ∀ i, D r i = D 0 i) ∧
        (∀ r ∈ T.records, ∀ i, corrected b L ε (ideal r i) (raw r i)
          (fun j => if j.2 then (D r i).p j.1 else (D r i).q j.1)) ∧
        ∀ r ∈ T.records, ∀ i (j : AxisIndex ↥(A.layout.group i)),
          let q := stationColumnEnergy L (D r i) (j.1.val,j.2)
          M * (normAmp q * xNorm 1 q) ≤ (R*ω)^2 := by
  obtain ⟨d,hd,hDesign⟩ := stationHeldList hF hτ
  refine ⟨d,hd,fun G hG => ?_⟩
  obtain ⟨κ,hκ,hScale⟩ := hDesign G hG
  refine ⟨κ,hκ,?_⟩
  intro χ hχ b p B hSize H Cinv V I hI P N k A hRows m M R ε hm hM hR hε hε₁ hεκ
  obtain ⟨K,hK,hHeld⟩ := hScale N
  obtain ⟨η,hη,hηε,hWriter,hReader⟩ := stationHeldList_tolerance A.layout hK hε
  refine ⟨η,hη,hηε,?_⟩
  intro L hL ω
  have hb : 0 < b := B.spans.1
  have hω : 0 ≤ ω := div_nonneg (Nat.cast_nonneg N) hb.le
  constructor
  · intro θ σ hσ sources ideal raw g hError hSmooth hSynthesis hGraph
    have hSelected : stationBoundedAxesOn N b G
        (fun i s => (P.right θ.val θ.property).f (A.sample θ i s)) :=
      stationArray_boundedAxes A θ (hRows θ)
    obtain ⟨hShift,hNorm,hEn⟩ :=
      hHeld B hSize θ.val θ.property (2*σ) hσ L hL _ hSelected id Function.injective_id
    obtain ⟨X,hX⟩ := stationWriterFrame_corrected w a sectors basis hx A θ σ sources
      hK.le hη.le hε hWriter hShift hNorm (fun i => ⟨(hEn i).1,(hEn i).2.1⟩) hError
    have hUpper := stationCorrectedEnergy c hL hm hω hM hR hX hε₁ hSmooth hSynthesis hGraph
    have hLower := stationCorrectedEnergy_lower c hb hL hκ hX hεκ
      (fun i => ⟨(hEn i).1,(hEn i).2.2⟩)
    exact ⟨X,hX,fun i => ⟨hLower i,hUpper i⟩⟩
  · intro C T date σ sources hDate ideal raw hError hSynthesis
    have hIdeal (r : Record) (hr : r ∈ T.records) (i : QG.Canonical.StationRows.Group k A.layout.rows) :
        Shift (fun j => ideal r i (j,false)) (fun j => ideal r i (j,true)) ∧
        (∀ j, normAmp (ideal r i j) ≤ K) ∧
        ∀ j, let u := weightedAmp (ideal r i j) (fun q => Real.sqrt (b*L*‖q‖))
          Amplitude u ∧ normAmp u ≤ K := by
      let θ := T.estimate r
      obtain ⟨hShift,hNorm,hEn⟩ :=
        hHeld B hSize θ.val θ.property (date r i) (hDate r hr i) L hL
          _ (hRows θ) (Subtype.val : ↥(A.layout.group i) → A.layout.Ports) Subtype.val_injective
      exact ⟨hShift,hNorm,fun j => ⟨(hEn j).1,(hEn j).2.1⟩⟩
    obtain ⟨D,hOutside,hD⟩ := stationReaderFrames_corrected a sectors basis hx date σ sources
      hK.le hη.le hε hReader (fun r hr i => (hIdeal r hr i).1)
      (fun r hr i => (hIdeal r hr i).2.1) (fun r hr i => (hIdeal r hr i).2.2) hError
    refine ⟨D,hOutside,hD,?_⟩
    intro r hr i
    obtain ⟨hSmooth,hSynth,hGraph⟩ := hSynthesis r hr i
    exact stationCorrectedEnergy c hL hm hω hM hR (hD r hr i) hε₁ hSmooth hSynth hGraph

end QG.Scalar.Measurements.Stations
