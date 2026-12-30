import QG.Scalar.Measurements.Stations.Readout.StationOccupiedWord
import QG.Scalar.Measurements.Stations.Readout.StationSharpInstalled
import QG.Scalar.Measurements.Stations.Readout.StationSwitchRate

/-! Fixed-record comparison with exact ports and the unaveraged pilot error. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

/-- The actual occupied word reaches the aligned port algebra at the sharp
width rate plus the deterministic switch rates. Its writer is independent
of the record and its phase is common to all bare superpositions. -/
theorem stationOccupiedTransfer (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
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
    ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ H ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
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
    ∀ U : ℝ → Unitary Y Y,
    StationSolution (fun t => ∑ i, Z.writeDrive sh sectors basis hx i t) 0 U →
    ∃ a : ℂ, ‖a‖ = 1 ∧
    (∀ v ∈ Z.inputs, ‖U (3*σ) v - a • Z.written v‖ ≤ pilotDecay N 4 ∧
      ‖Z.writerDefect sh sectors basis hx U v‖ ≤ H*N*Real.sqrt k.m/b) ∧
    ∀ r : ↥T.records, ‖(T.estimate r.val).val-β.val‖ ≤ pilotDecay N (31/8) →
    ∃ V : Mask → Unitary Y Y,
    (¬D.vetoed five r.val → ∀ mask, Z.RawAligned sh sectors basis hx mask r (V mask) (V five)) ∧
    ∀ mask, Z.Transfers mask r.val r.property (V mask) ∧
    ((∀ i, rowEnabled T D.date D.allow mask r.val i →
      let g' := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r.val i j.1 j.2).axis
      stationSynthesisBound g' m ∧
      ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let z := toEnergy c (∑ j, v j • g' j)
        ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    ∀ U' : ℝ → Unitary Y Y,
    StationSolution (Z.readerDrive sh sectors basis hx mask r.val) T.finish U' →
    ∃ a' : ℂ, ‖a'‖ = 1 ∧
    ∀ v ∈ Z.inputs, ‖U' P.time (U (3*σ) v) - a' • V mask v‖ ≤
      K*(pilotDecay N (3/2) + pilotDecay N (-5/2)*‖(T.estimate r.val).val-β.val‖)) := by
  obtain ⟨d,hd,word⟩ := stationOccupiedWord w hF hS hτ sh sectors basis hx
  refine ⟨d,hd,?_⟩
  intro χ hχ p b B hb hSize c₀ V I hI P hEquator n hn ρ κ γ M₀ G R m hρ hκ hγ hM₀ hG hR hm
  obtain ⟨C₀,hC₀,K₀,hK₀,K₁,hK₁,H,hH,occupied⟩ :=
    word B hb hSize V I hI hEquator hn hρ hγ hM₀ hG hR hm
  obtain ⟨K,hK,align⟩ := stationSharpInstalled hF B.spans.1 hγ hG hR hn
  refine ⟨C₀,hC₀,2+K,by linarith only [hK],H,hH,?_⟩
  intro C hC M hM η hη hr
  filter_upwards [occupied C hC hM hη hr, align, stationSwitchRate hρ hκ hγ hK₀ hK₁,
    eventually_gt_atTop (0:ℕ)] with N hO hA hRate hN
  intro k A hLevel hRows hDensity hFull hCols h f hAxes hVary hVary' L C₅ E T D W β Y Z J q hq u hu
    σ hσ hp hσ' herr herr' g ω hNorm hEnergy hGap hDrop hBands U hU
  obtain ⟨a,ha,hWork,hRead⟩ := hO A hLevel hRows hFull hCols hAxes hVary hVary' Z J hq hu
    hσ hp hσ' herr herr' hNorm hEnergy hGap hDrop hBands U hU
  have hw := (hRate A.layout hRows hDensity hFull 0 (Nat.zero_le _)).1
  refine ⟨a,ha,fun v hv => ⟨(hWork v hv).1.trans hw,(hWork v hv).2⟩,?_⟩
  intro r hGood
  obtain ⟨V',hV',hRaw⟩ := hA A hLevel hFull hCols hAxes hVary Z (herr β) herr'
    sh sectors basis hx r hGood
  refine ⟨V',hRaw,fun mask => ⟨(hV' mask).1,?_⟩⟩
  intro hLocal U' hU'
  obtain ⟨a',ha',hBoth⟩ := hRead mask r hGood hLocal U' hU'
  have ha₀ : ‖a*a'‖ = 1 := by rw [norm_mul,ha,ha',one_mul]
  refine ⟨a*a',ha₀,?_⟩
  intro v hv
  have hd' := (hRate A.layout hRows hDensity hFull _
    (stationEnabledRows_spec D mask r.val r.property).2.2).2
  let price := pilotDecay N (3/2) + pilotDecay N (-5/2)*‖(T.estimate r.val).val-β.val‖
  have hPrice : pilotDecay N (3/2) ≤ price :=
    le_add_of_nonneg_right (mul_nonneg (pilotDecay_pos hN _).le (norm_nonneg _))
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((a*a') • Z.received mask r.val r.property v) _).trans
  rw [add_mul (2:ℝ),two_mul]
  refine add_le_add ((hBoth v hv).trans (add_le_add
    (hw.trans ((pilotDecay_antitone hN (by norm_num : (3:ℝ)/2 ≤ 4)).trans hPrice))
    (hd'.trans hPrice))) ?_
  rw [← smul_sub,norm_smul,ha₀,one_mul,norm_sub_rev]
  exact (hV' mask).2 v hv

end QG.Scalar.Measurements.Stations
