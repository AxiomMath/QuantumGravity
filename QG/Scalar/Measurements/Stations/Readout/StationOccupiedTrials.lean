import QG.Scalar.Measurements.Stations.Readout.StationOccupiedTransfer
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryTrials
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

/-! The occupied trials at the actual scales and ideal record weights. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical InnerProductSpace
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

/-- Choose the common cap before the scales, then the rapid tolerance before
the array, dilation, true member, idle, public law and physical columns. -/
theorem stationOccupiedTrials (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) (hτ : 0 < τ)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p), 4*b < τ →
    (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {c₀ : ℝ} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse Barriers.modes (B.D θ) true c₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    (∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val))) →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {ρ κ γ M₀ G R m : ℝ},
      0 < ρ → 0 < κ → 0 < γ → 1 ≤ M₀ → 0 ≤ G → 0 ≤ R → 1 ≤ m →
    ∀ {R₀ : ℝ}, 0 ≤ R₀ →
    ∃ C₀ ≥ (1:ℝ), ∃ H ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ {scale : ℕ → ℕ} (levels : ∀ n, Scale (scale n)), Tendsto scale atTop atTop →
    Tendsto (fun n => (levels n).s) atTop atTop →
    (∀ n, ((levels n).qubits : ℝ) ≤ C * (scale n:ℝ)^3) →
    ∀ {err : ℕ → ℝ}, (∀ n, 0 ≤ err n) → rapid atTop (fun n => scale n) err →
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ rapid atTop (fun n => scale n) δ ∧
    ∀ᶠ l in atTop,
    let N := scale l
    let k := levels l
    let ε := err l
    ∀ A : Slots P k,
    k.level = n → ρ*N ≤ (k.rows:ℝ) → κ*(N:ℝ)^2 ≤ (k.cols:ℝ)*k.s →
    (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    let f := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) →
    StationVaryArray S P N R h → StationVaryArray S P N R f →
    ∀ {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (Z : StationSharpRows D W β Y)
      (J : StationAzimuthBasis Barriers.modes) {q : Finset ℕ}, (∀ i, Disjoint q (T.bands i).band) →
    ∀ {u : ℝ}, 0 < u →
    let σ := (W β).σ
    σ = stationWriterWidth k b/2 → StationPulseBounds (W β).h σ M₀ →
    D.σ = stationReaderWidth k b/2 →
    (∀ θ, (W θ).approximationError ≤ pilotDecay N 6) → D.approximationError ≤ pilotDecay N 6 →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun i => ((W β).sources i j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m →
    (∀ a : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, a j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
    (∀ i, Z.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    (∀ i, |Z.drop i| ≤ M₀*N*k.m/(k.s*b)) →
    (∀ i, ∀ s ∈ Icc (-σ) σ, StationBandFrame (J.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none) s)) →
    let Rcv := Z.calibrated sh sectors basis hx
    ∀ (decode : TripleDecoders Rcv E),
    (∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc))) →
    ∀ (b₀ : ℕ → Z.idle.E), Orthonormal ℂ b₀ → ∀ y : Z.idle.E, ‖y‖ = 1 →
    ∀ (he : ∀ i r, T.authorized i r)
      (V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H)
      (prob : Record → ℝ),
    (∀ r : ↥T.records, 0 ≤ prob r.val) → (∑ r : ↥T.records, prob r.val) = 1 →
    let pilot := fun i r j => V₀ i r j (T.arms i r).stop
    pilotRecordDistance T prob (pilotCyclicWeight (pilotOrdinaryKernel T pilot he)) ≤ ε →
    let d := fun r : ↥T.records => ‖(T.estimate r.val).val-β.val‖
    let good := fun r : ↥T.records => d r ≤ pilotDecay N (31/8) ∧ ¬D.vetoed five r.val
    (∑ r : ↥T.records, prob r.val * (@ite ℝ (good r) (Classical.propDecidable _) 0 1)) ≤ ε →
    (∑ r : ↥T.records, prob r.val * (d r)^2) ≤ R₀*(pilotDecay N 4)^2 →
    (∀ r : ↥T.records, good r → ∀ mask, ∀ i, rowEnabled T D.date D.allow mask r.val i →
      let g' := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r.val i j.1 j.2).axis
      stationSynthesisBound g' m ∧
      ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let z := toEnergy c (∑ j, v j • g' j)
        ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    (∀ mask, StationOrdinaryWord Z.R T he V₀
      (Z.writeDrive sh sectors basis hx) (Z.readBand sh sectors basis hx mask) (3*σ) ε) →
    (∀ mask, StationDataTest Z.R T (Z.writeDrive sh sectors basis hx)
      (Z.readBand sh sectors basis hx mask) (3*σ) ε) →
    (∀ (U : ℝ → Unitary Y Y) (V : Mask → ↥T.records → ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ j, Z.writeDrive sh sectors basis hx j s) 0 U →
      (∀ M r, StationSolution (Z.readerDrive sh sectors basis hx M r.val) T.finish (V M r)) →
      ∀ M, T.disk ∈ M →
      let J := fun r : ↥T.records =>
        stationOrdinaryTrial Z.R T pilot r.val (V M r P.time) (U (3*σ))
      ∃ B₀ : ↥T.records → Between k.Message Y,
        (∀ X a b, ⟪a,Canonical.Stations.received Rcv (W β) M X b⟫_ℂ =
          ∑ r, ⟪B₀ r a,Z.R.right.pull (Z.terminalRead sh sectors basis hx r X) (B₀ r b)⟫_ℂ) ∧
        ∃ η ≥ (0:ℝ), Fintype.card (↥T.records) * (2*η) ≤ ε ∧
          ∀ r a, ‖a‖ = 1 → ‖B₀ r a - J r (Z.R.pair x.o (Z.encoded a y))‖ ≤ η) →
    (∀ U : ℝ → Unitary Y Y, StationSolution (fun t => ∑ i, Z.writeDrive sh sectors basis hx i t) 0 U →
      ∀ v ∈ Z.inputs, ‖Z.writerDefect sh sectors basis hx U v‖ ≤ H*N*Real.sqrt k.m/b) ∧
    (∀ ρ σ₀, Reduced (atPilot T (W β)) ρ σ₀ → pilotRecordDistance T (T.probability σ₀) prob ≤ 3*ε) ∧
    ∀ M : Mask, ∀ hd : T.disk ∈ M,
      (∃ K : Chronology Rcv (W β) M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
        StationRows.decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull (δ l)) ∧
      (∀ Q : Mask, Q ⊆ M → Q.card ≤ 2 →
        PrivateAccess (Canonical.Stations.received Rcv (W β) M) (memoryAlgebra Rcv Q) (δ l)) ∧
      restrictedError (Canonical.Stations.received Rcv (W β) M)
        (Canonical.Stations.received Rcv (W β) five)
        (memoryAlgebra Rcv M) (C*(N:ℝ)^(-3/2:ℝ)) := by
  obtain ⟨d,hd,transfer⟩ := stationOccupiedTransfer w hF hS hτ sh sectors basis hx
  refine ⟨d,hd,?_⟩
  intro χ hχ p b B hb hSize c₀ V I hI P hEquator n hn ρ κ γ M₀ G R m hρ hκ hγ hM₀ hG hR hm R₀ hR₀
  obtain ⟨C₀,hC₀,K,hK,H,hH,hCap⟩ :=
    transfer B hb hSize V I hI hEquator hn hρ hκ hγ hM₀ hG hR hm
  obtain ⟨C₁,hC₁,rates⟩ := stationRecordedRates hK hR₀
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left _ _),H,hH,?_⟩
  intro C hC M hM η hη hRapid scale levels hScale hs hCount err hErr hFast
  obtain ⟨ℓ,hℓ,hLoss,hPrice⟩ := rates hScale hs hErr hFast
  have hC' : 0 < C := zero_lt_one.trans_le (hC₁.trans ((le_max_right ..).trans hC))
  obtain ⟨t,δ,hδ,hMod⟩ := station_recovery_envelope hScale levels hC' hCount (station_rapid_add hLoss hLoss)
  refine ⟨δ,fun i => (hMod i).1.le.trans (hMod i).2.2.2.1,hδ,?_⟩
  filter_upwards [hScale.eventually (hCap C ((le_max_left ..).trans hC) hM hη hRapid),
    hPrice,hScale.eventually_gt_atTop 0] with l hN hPrice hPos
  intro N k ε A hLevel hRows hDensity hFull hCols h f hAxes hVary hVary' L C₅ E T D W β Y Z J q hq u hu
    σ hσ hp hσ' herr herr' g ω hNorm hEnergy hGap hDrop hBands Rcv decode hDecode
    b₀ hb₀ y hy he V₀ prob hProb hSum pilot hDist dist good hBad hMoment hLocal hWord hTest hPhysical
  have hOccupied := hN A hLevel hRows hDensity hFull hCols hAxes hVary hVary' Z J hq hu
    hσ hp hσ' herr herr' hNorm hEnergy hGap hDrop hBands
  constructor
  · intro U hU v hv
    obtain ⟨_,_,hWork,_⟩ := hOccupied U hU
    exact (hWork v hv).2
  let price (r : ↥T.records) := K*(pilotDecay N (3/2) + pilotDecay N (-5/2)*dist r)
  have hDist₀ (r : ↥T.records) : 0 ≤ dist r := norm_nonneg _
  obtain ⟨hBell,hRaw⟩ := hPrice.2 (fun r => prob r.val) dist good hProb hSum hDist₀
    (fun r hr => hr.1) hBad hMoment
  have hRaw' := hRaw.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hC)
    (pilotDecay_pos hPos _).le)
  obtain ⟨ht,hℓt,hRoot,htδ,hInfo⟩ := hMod l
  have h₂ : 2*ℓ l ≤ t l := by
    rw [two_mul]
    exact (le_abs_self _).trans hℓt
  have h₁ : 32 * Real.sqrt (ℓ l) ≤ t l :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((le_add_of_nonneg_right (hℓ l)).trans (le_abs_self _))) (by norm_num : (0:ℝ) ≤ 32)).trans hRoot
  refine Z.ordinaryTrials sh sectors basis hx b₀ hb₀ y hy he V₀ prob hProb hSum
    (hErr l) hWord hTest decode hDecode price good ⟨hBell,hRaw'⟩ (hℓ l)
    h₂ ht h₁ htδ hInfo hDist hPhysical ?_
  intro U V' hU hV r hr
  obtain ⟨_,_,_,hRead⟩ := hOccupied U hU
  obtain ⟨Z',hRawZ,hTransfer⟩ := hRead r hr.1
  have hPrice₀ : 0 ≤ price r := mul_nonneg (zero_le_one.trans hK)
    (add_nonneg (pilotDecay_pos hPos _).le (mul_nonneg (pilotDecay_pos hPos _).le (hDist₀ r)))
  exact ⟨hr.2,hPrice₀,hPrice.1 (dist r) ⟨hDist₀ r,hr.1⟩,Z',hRawZ hr.2,
    fun mask => (hTransfer mask).1,fun mask => (hTransfer mask).2 (hLocal r hr mask) _ (hV mask r)⟩

end QG.Scalar.Measurements.Stations
