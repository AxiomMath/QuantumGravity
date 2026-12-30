import QG.Scalar.Measurements.Stations.Readout.StationMarkLimit
import QG.Scalar.Measurements.Stations.Readout.StationMarkTested
import QG.Scalar.Measurements.Stations.Readout.StationMarkTransport
import QG.Scalar.Measurements.Stations.Writing.StationWriterBand
import QG.Scalar.Measurements.Stations.Writing.StationCopyDrive
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorFactor

/-! Tested marked access on the actual writer rows. -/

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

open private stationSumSolution from QG.Scalar.Measurements.Stations.Writing.StationCopyDrive

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {S : History → Tangent}

/-- The marked read on the physical writer inherits the tested recovery
rate through the common ordinary evolution and field pull. -/
theorem stationMarkRows (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (hLin : Canonical.Linearizes e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ δ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b τ cap Cinv : ℝ} {p : Param}
      {B₀ : SeedBox e hχ b τ p} (_A₀ : StationProbeBox B₀ cap) (hτ : 0 < τ),
    cap ≤ stationSphericalCap e hτ → cap ≤ min e.small (e.time/τ) →
    StationFittedMarks w S B₀ hτ →
    (∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B₀ K) →
    ∀ (V₀ : ∀ θ ∈ Metric.closedBall p B₀.r, Canonical.Null.Inverse Barriers.modes (B₀.D θ) true Cinv),
    (∀ θ hθ, StationWaveReading (V₀ θ hθ) (stationProbeFace (B₀.D θ))) →
    ∀ (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B₀.prior hτ V₀ I hI
    ∀ {K₀ : ℝ}, StationAngularTransport S P K₀ →
    ∀ {ρ γ γ' M₀ G : ℝ}, 0 < b → 0 < ρ → 0 < γ → 0 < γ' → 1 ≤ M₀ → 0 < G →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {m : ℝ}, 1 ≤ m →
    ∃ C₀ ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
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
    ∀ (_band : ∀ q : Mask, q.card = 3 → StationBandRead C₅ k q)
      {I₀ Y : Hilbert} (Q : Split x.H I₀ Y)
      (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
      (enter : Between k.Message Y),
    ∀ᶠ L in atTop, ∀ hL : 0 < L, ∃ ε > (0:ℝ),
    ∀ {T : PilotPlan w P N L C} {D : Reader w S A T}
      {W : ∀ θ, Writer w S P A E θ L C} {β : P.box} (B : StationSharpRows D W β Y)
      (y : B.idle.E) (hy : ‖y‖ = 1) {K : Hilbert} (J : Split (W β).lab.H K Y),
    (∀ X, Q.left.pull X = B.R.left.pull X) →
    (∀ X, Q.left.pull X = J.left.pull ((W β).lab.split.left.pull X)) →
    (∀ j, FlightStockProgram (stationWriterFlagKey k) (W β).T (groupAt k j none)
      j ⌊C*k.m/k.s⌋₊ write hL (W β).lab J ((W β).V j)) →
    B.writeDrive sh sectors basis hx =
      (fun i s => J.left.pull (stationWriterCommand sh sectors basis hx (W β) β hL i s)) →
    (∃ r : K.E, ‖r‖ = 1 ∧ ∀ v, enter v = J.pair ((W β).lab.split.pair x.o ((W β).encoded v)) r) →
    (∀ v, ((stationStockInsert (Records.swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
      ((B.logicalInput y hy).comp (tensorRegisterIso E.outer))) v = enter v) →
    (∀ j s, ∃ a : Amp, StationLaunchGraph c ε a (rows β j s) ∧ FlightZeroMean a ∧
      ((W β).sources j s).axis = dilate L ((S [(P.z β.val,2*(W β).σ)]).direct a)) →
    Canonical.Null.PatchCommutation w (P.right β.val β.property) S →
    ∀ (Z : StationAzimuthBasis Barriers.modes) {q : Finset ℕ},
    (∀ i, Disjoint q (T.bands i).band) →
    ∀ {u : ℝ}, 0 < u → xNorm 6 (energyData c (P.z β.val)) ≤ δ →
    Nonempty (StationEquatorFamily (P.D β.val)) →
    let σ := (W β).σ
    σ = stationWriterWidth k b/2 → StationPulseBounds (W β).h σ M₀ →
    (W β).approximationError ≤ pilotDecay N 6 →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun p => ((W β).sources p j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m →
    (∀ a : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, a j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
    (∀ i, B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    (∀ i, |B.drop i| ≤ M₀*N*k.m/(k.s*b)) →
    (∀ i, ∀ s ∈ Icc (-σ) σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none) s)) →
    (∀ i : k.Ports, ∀ s, let H := Z.space q (stationAzimuthWindow N u i.2.1)
      ‖ampLp (f β i s) - H.starProjection (ampLp (f β i s))‖ ≤ η N) →
    ∀ ξ ≥ δm l, MarkAccess (W β) ξ := by
  obtain ⟨δ, hδ, hTested⟩ := stationMarkTested w hΦ sh sectors basis hx
  refine ⟨δ, hδ, ?_⟩
  intro χ hχ b τ cap Cinv p B₀ A₀ hτ hc hcap fit lines V₀ hV I hI P K₀ hAngular
    ρ γ γ' M₀ G hb hρ hγ hγ' hM₀ hG n hn m hm
  obtain ⟨C₀, hC₀, hTestedCap⟩ := hTested P hb hρ hγ hγ' hM₀ hG hn hm
  refine ⟨C₀, hC₀, ?_⟩
  intro C hCap M hM η hη hηRapid ζ hζ hζRapid scale levels hScale hLevels hCount
  obtain ⟨δm, hδm, hRapid, hTestedScale⟩ :=
    hTestedCap C hCap hM hη hηRapid hζ hζRapid levels hScale hLevels hCount
  refine ⟨δm, hδm, hRapid, ?_⟩
  have hC : 0 < C := zero_lt_one.trans_le (hC₀.trans hCap)
  have hPulseBound : 0 < M₀ := zero_lt_one.trans_le hM₀
  filter_upwards [hTestedScale, hScale.eventually_gt_atTop (0 : ℕ)] with l hTestedN hN
  intro N k A hLevel hLow hDensity hRows hCols f rows hAxes M₂ hVary hVaryRows C₅ E hFive
    band I₀ Y Q write enter
  have hBounded (β : P.box) : ScalarModel.Stations.boundedAxes k b G (f β) := hAxes β
  have hMarked := stationMarkLimit A₀ hc fit lines V₀ hV I hI sh sectors basis hx A hAngular
    hBounded hVary hΦ hLin hcap E hFive hN hC Q write enter (pilotDecay N 6) hPulseBound band
    hVaryRows (ζ N) (hζ N)
  filter_upwards [hMarked] with L hAt
  intro hL
  obtain ⟨ε, hε, hMark⟩ := hAt hL
  refine ⟨ε, hε, ?_⟩
  intro T D W β B y hy K J hSplit hWriterSplit hStock hDrive hEnter hInput hLaunch hComm
    Z q hq u hu hSmall hEquator σ hWidth hPulse hError g ω hSynthesis hEnergy hDrop hDropBound
    hFrames hProject ξ hξ
  have hBand (i : Fin k.s) :=
    B.writeDrive_band sh sectors basis hx hΦ i hM.le hPulse (hFrames i)
  obtain ⟨_, O, hO₀, hODE⟩ := stationSumSolution (B.writeDrive sh sectors basis hx)
    (fun _ => M₀/(W β).σ*2) (fun i => (hBand i).skew) (fun i => (hBand i).bound)
    (fun i => (hBand i).strong) 0
  have hO : StationSolution (fun s => ∑ i, B.writeDrive sh sectors basis hx i s) 0 O :=
    ⟨hO₀, hODE⟩
  have hSum := congrArg
    (fun G : Fin k.s → ℝ → Op Y => fun s => ∑ i, G i s) hDrive
  have hWriterODE : StationSolution (fun s => ∑ j, J.left.pull
      (stationWriterCommand sh sectors basis hx (W β) β hL j s)) 0 O := hSum ▸ hO
  refine station_markAccess (W β) hL hComm (W β).length.2.2.1.1.le ?_
  intro t ht
  obtain ⟨columns, hColumns, frame, hFrame⟩ := hMark β (W β) J hWriterSplit hStock hError
    hLaunch hPulse O hWriterODE hEnter t ht
  refine ⟨frame, fun mask hMask => ?_⟩
  obtain ⟨read, hComparison⟩ := hFrame mask hMask
  obtain ⟨factor⟩ := stationColumnFactor_exists columns (survivorMarkIndex k mask)
  let input := (stationStockInsert (Records.swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
    ((B.logicalInput y hy).comp (tensorRegisterIso E.outer))
  have hPhysical := hComparison factor input hInput
  simp only [hSplit] at hPhysical
  exact ⟨read, hTestedN A hLevel hLow hDensity hRows hCols B Z hq hu hSmall hEquator
    hWidth hPulse hError hSynthesis hEnergy hDrop hDropBound hFrames O hO
    (hAxes β) hProject columns hColumns y hy t frame hMask (band mask hMask) factor read hPhysical ξ hξ⟩

end QG.Scalar.Measurements.Stations
