import QG.Scalar.Measurements.Stations.Readout.StationReaderOccupied
import QG.Scalar.Measurements.Stations.Writing.StationWriterOccupied
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryProduct
import QG.Scalar.Measurements.Stations.Readout.StationSharpCalibration

/-! The fixed-record data evolution on the full occupied input space. -/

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

/-- Compare the solutions used by the instrument, omitting the intervening
pilot for the fixed-record data test. The writer phase and occupied work
are uniform over all records. Every good reader uses just one further
phase, independent of the bare letters and the extra idle system's state. -/
theorem stationOccupiedWord (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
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
    ∀ {n : ℕ}, 14 ≤ n → ∀ {ρ γ M₀ G R m : ℝ},
      0 < ρ → 0 < γ → 1 ≤ M₀ → 0 ≤ G → 0 ≤ R → 1 ≤ m →
    ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ K' ≥ (1:ℝ), ∃ H ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
    k.level = n → ρ*N ≤ (k.rows:ℝ) →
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
    let ε := (Real.sqrt (5*k.rows*k.cols:ℝ))⁻¹
    let ε' := (Real.sqrt k.cols)⁻¹
    ∃ a : ℂ, ‖a‖ = 1 ∧
    (∀ v ∈ Z.inputs, ‖U (3*σ) v - a • Z.written v‖ ≤ k.s*(K*ε^3) ∧
      ‖Z.writerDefect sh sectors basis hx U v‖ ≤ H*N*Real.sqrt k.m/b) ∧
    ∀ (mask : Mask) (r : ↥T.records), ‖(T.estimate r.val).val-β.val‖ ≤ pilotDecay N (31/8) →
    (∀ i, rowEnabled T D.date D.allow mask r.val i →
      let g' := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r.val i j.1 j.2).axis
      stationSynthesisBound g' m ∧
      ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let z := toEnergy c (∑ j, v j • g' j)
        ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2)) →
    ∀ U' : ℝ → Unitary Y Y,
    StationSolution (Z.readerDrive sh sectors basis hx mask r.val) T.finish U' →
    ∃ a' : ℂ, ‖a'‖ = 1 ∧ ∀ v ∈ Z.inputs,
      ‖U' P.time (U (3*σ) v) - (a*a') • Z.received mask r.val r.property v‖ ≤
        k.s*(K*ε^3) + ((stationEnabledRows D mask r.val r.property).length:ℝ)*(K'*ε'^3) := by
  obtain ⟨d₀,hd₀,hWriter⟩ := stationWriterOccupied w hF sh sectors basis hx
  obtain ⟨d₁,hd₁,hReader⟩ := stationReaderOccupied hF hS hτ
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
  intro χ hχ p b B hb hSize c₀ V I hI P hEquator n hn ρ γ M₀ G R m hρ hγ hM₀ hG hR hm
  obtain ⟨Cw,hCw,K,hK,H,hH,hW⟩ := hWriter P B.spans.1 hρ hγ hM₀ hn hm
  obtain ⟨Cr,_,K',hK',hD⟩ := hReader B hb
    (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).2) V I hI hn hγ hG hR (zero_le_one.trans hm)
  refine ⟨max Cw Cr,hCw.trans (le_max_left _ _),K,hK,K',hK',H,hH,?_⟩
  intro C hC M hM η hη hRapid
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hC
  filter_upwards [hW C h₀ hM hη hRapid,hD C h₁,eventually_ge_atTop 1] with N hw hd hN
  intro k A hLevel hRows hFull hCols h f hAxes hVary hVary' L C₅ E T D W β Y Z J q hq u hu
    σ hσ hp hσ' herr herr' g ω hNorm hEnergy hGap hDrop hBands U hU ε ε'
  have hβ : xNorm 6 (energyData c (P.z β.val)) ≤ d₀ :=
    (lt_min_iff.mp (hSize β.val β.property)).1.le
  have he : (W β).approximationError ≤ 1 :=
    (herr β).trans (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (by norm_num))
  obtain ⟨a,ha,hEnd⟩ := hw A hLevel hRows hFull hCols Z J hq hu hβ (hEquator β) hσ hp he
    hNorm hEnergy hGap hDrop hBands U hU
  refine ⟨a,ha,hEnd,?_⟩
  intro mask r hr hLocal U' hU'
  obtain ⟨a',ha',hRead⟩ := hd A hLevel hFull hCols hAxes hVary hVary' Z hσ' herr herr'
    sh sectors basis hx mask r.val r.property hr (hEquator (T.estimate r.val)) hLocal U' hU'
  refine ⟨a',ha',?_⟩
  intro v hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U' P.time (a • Z.written v)) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (hEnd v hv).1
  · rw [map_smul, mul_smul, ← smul_sub, norm_smul, ha, one_mul]
    exact hRead v hv

end QG.Scalar.Measurements.Stations
