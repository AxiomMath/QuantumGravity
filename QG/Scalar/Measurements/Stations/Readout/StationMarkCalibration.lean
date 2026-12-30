import QG.Scalar.Measurements.Stations.Readout.StationMarkInput

/-! Uniform marked access on the selected writer, before the tables are programmed. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (groupAt)
open QG.Scalar QG.Scalar.Fields
open scoped Classical InnerProductSpace Interval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {S : History → Tangent}

/-- A single choice of the record register and the unpowered input
suffices for all the physical marks, levels and programmed arms. The
launch tolerance is chosen after dilation and before the marked axes. -/
theorem stationMarkCalibration (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (hLin : Canonical.Linearizes e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ δ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b τ cap Cinv : ℝ} {p : Param}
      {B₀ : SeedBox e hχ b τ p} (_A₀ : StationProbeBox B₀ cap) (hτ : 0 < τ),
    cap ≤ δ → cap ≤ stationSphericalCap e hτ → cap ≤ min e.small (e.time/τ) →
    StationFittedMarks w S B₀ hτ →
    (∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B₀ K) →
    ∀ (V₀ : ∀ θ ∈ Metric.closedBall p B₀.r, Canonical.Null.Inverse Barriers.modes (B₀.D θ) true Cinv),
    (∀ θ hθ, StationWaveReading (V₀ θ hθ) (stationProbeFace (B₀.D θ))) →
    ∀ (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B₀.prior hτ V₀ I hI
    BothFaces w S P → ∀ {K₀ : ℝ}, StationAngularTransport S P K₀ →
    ∀ {ρ γ γ' M₀ G : ℝ}, 0 < b → 0 < ρ → 0 < γ → 0 < γ' → 1 ≤ M₀ → 0 < G →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {m : ℝ}, 1 ≤ m →
    ∃ C₀ ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ hC : 1 ≤ C, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ {ζ : ℕ → ℝ}, (∀ N, 0 < ζ N) → rapid atTop (fun N : ℕ => (N:ℝ)) ζ →
    ∀ {scale : ℕ → ℕ} (levels : ∀ l, Scale (scale l)), Tendsto scale atTop atTop →
    Tendsto (fun l => (levels l).s) atTop atTop →
    (∀ l, ((levels l).qubits : ℝ) ≤ C * (scale l:ℝ)^3) →
    ∃ δm : ℕ → ℝ, (∀ l, 0 ≤ δm l) ∧ rapid atTop (fun l => scale l) δm ∧
    ∀ᶠ l in atTop,
    let N := scale l
    let k := levels l
    ∀ (A : Slots P k),
    k.level = n → ρ*N ≤ (k.rows:ℝ) → γ'*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s →
    (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let f := fun (β : P.box) i s => (P.right β.val β.property).f (A.sample β i s)
    let rows := fun (β : P.box) i s => (P.right β.val β.property).f (A.rowSample β i s)
    (∀ β, stationBoundedAxesOn N b G (f β)) →
    ∀ {M₂ : ℝ}, StationVaryArray S P N M₂ f → StationVaryArray S P N M₂ rows →
    ∀ {C₅ : Encoder} (E : Code k C₅), FiveCode C₅ →
    ∀ κ : Fin 6 → ℝ,
    ∀ᶠ L in atTop, ∀ hL : 0 < L, ∃ ε > (0:ℝ),
    ∀ (T : PilotPlan w P N L C), (∀ i, T.K i = κ i * ScalarModel.Stations.frequency N i) →
    (∀ i r, T.authorized i r) → ∀ β : P.box,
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
      (e₀ : ℝ) (_he₀ : 0 ≤ e₀)
      (_bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
    W β = stationCalibratedWriter A E β hL F sh sectors basis hx
      (zero_lt_one.trans_le hC) hwidth sources hclear err hc Q hscale →
    (∀ j s, ∃ a : Amp, StationLaunchGraph c ε a (rows β j s) ∧ FlightZeroMean a ∧
      ((W β).sources j s).axis = dilate L ((S [(P.z β.val,2*(W β).σ)]).direct a)) →
    ∀ (Z : StationAzimuthBasis Barriers.modes) {q : Finset ℕ},
    (∀ i, Disjoint q (T.bands i).band) →
    ∀ {u : ℝ}, 0 < u →
    σ = stationWriterWidth k b/2 → StationPulseBounds (W β).h (W β).σ M₀ →
    (W β).approximationError ≤ pilotDecay N 6 →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun p => ((W β).sources p j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m →
    (∀ a : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, a j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
    (∀ i, stationBeforeMean (Q i) - stationAfterMean (Q i) ≤ M₀*N*k.m/(k.s*b)) →
    (∀ i, ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) →
    (∀ i : k.Ports, ∀ s, let H := Z.space q (stationAzimuthWindow N u i.2.1)
      ‖ampLp (f β i s) - H.starProjection (ampLp (f β i s))‖ ≤ η N) →
    ∀ ξ ≥ δm l, MarkAccess (W β) ξ := by
  obtain ⟨δ,hδ,mark⟩ := stationMarkRows w hΦ hLin sh sectors basis hx
  refine ⟨δ,hδ,?_⟩
  intro χ hχ b τ cap Cinv p B₀ A₀ hτ hδ₀ hc hcap fit lines V₀ hV I hI P hFaces K₀ hAngular
    ρ γ γ' M₀ G hb hρ hγ hγ' hM₀ hG n hn m hm
  obtain ⟨C₀,hC₀,markCap⟩ := mark A₀ hτ hc hcap fit lines V₀ hV I hI hAngular
    hb hρ hγ hγ' hM₀ hG hn hm
  refine ⟨C₀,hC₀,?_⟩
  intro C hCap hC M hM η hη hηRapid ζ hζ hζRapid scale levels hScale hLevels hCount
  obtain ⟨δm,hδm,hRapid,markScale⟩ := markCap C hCap hM hη hηRapid hζ hζRapid
    levels hScale hLevels hCount
  refine ⟨δm,hδm,hRapid,?_⟩
  filter_upwards [markScale] with l markN
  intro N k A hLevel hLow hDensity hRows hCols f rows hAxes M₂ hVary hVaryRows C₅ E hFive κ
  let band (q : Mask) (hq : q.card = 3) := Classical.choice (stationBandRead_exists C₅ hFive k q hq)
  obtain ⟨records,hRecords⟩ := stationTerminalMenu w P N κ
  obtain ⟨Y₀,Idle,Rest,Y,U,R,z,write,_,enter,hz,hSplit⟩ := stationTerminalSplits A E records
  have markL := markN A hLevel hLow hDensity hRows hCols hAxes hVary hVaryRows E hFive
    band R write enter
  filter_upwards [markL] with L markAt
  intro hL
  obtain ⟨ε,hε,atTable⟩ := markAt hL
  refine ⟨ε,hε,?_⟩
  intro T hCarrier he β W D σ h ref F hwidth sources hclear err hCorr Q hscale
    e₀ he₀ bound hW hLaunch Z q hq u hu hWidth hPulse hError g ω hSynth hEnergy hGap hFrames hProj
  obtain ⟨X,hw,_,hIn⟩ := hSplit T.records (hRecords T hCarrier he)
  have hc₀ := zero_lt_one.trans_le hC
  obtain ⟨B,y,hy,K,J,hR,hField,hStock,hDrive,hEnter,hInput,hDrop⟩ :=
    stationMarkInput β hL F sh sectors basis hx hc₀ hwidth sources hclear err hCorr Q hscale W D
      e₀ he₀ bound X U R (z 0) (hz.norm_eq_one 0) write enter hw hIn hW
  have hGap' (i) : |B.drop i| ≤ M₀*N*k.m/(k.s*b) := by
    rw [hDrop i,hW]
    change |stationBeforeMean (Q i) - stationAfterMean (Q i)| ≤ _
    rw [abs_of_nonneg (le_trans (by positivity) (hscale i).1)]
    exact hGap i
  have hσ : (W β).σ = σ := by rw [hW]; rfl
  exact atTable B y hy J hR hField hStock hDrive hEnter hInput hLaunch
    (hFaces.2.1 β).2.1 Z hq hu ((A₀.size _ β.property).le.trans hδ₀)
    ⟨(A₀.family _ β.property).toStationEquatorFamily⟩ (hσ.trans hWidth)
    hPulse hError hSynth hEnergy hDrop hGap' hFrames hProj

end QG.Scalar.Measurements.Stations
