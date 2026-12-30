import QG.Scalar.Measurements.Stations.Readout.StationReaderLists
import QG.Scalar.Measurements.Stations.Readout.StationReaderScale
import QG.Scalar.Measurements.Stations.Readout.StationReaderSwitched
import QG.Scalar.Measurements.Stations.Readout.StationReaderVelocity
import QG.Scalar.Measurements.Stations.Readout.StationReaderWindow

/-! The occupied reader on the retained sharp columns at the fitted dates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {F : Geometry.EinsteinFlow c} {τ : ℝ}

/-- The constants are fixed before the cap, the registered scale, the
mask and the record. The velocity comparison uses a larger window about
the fitted date while the actual switch has the reserved duration. -/
theorem stationReaderOccupied (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p), 4*b < τ →
    (∀ θ ∈ closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {c₀ : ℝ} {H : Harmonics} (V : ∀ θ ∈ closedBall p B.r,
      Canonical.Null.Inverse H (B.D θ) true c₀) (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ {n : ℕ}, 14 ≤ n → ∀ {γ G R m : ℝ}, 0 < γ → 0 ≤ G → 0 ≤ R → 0 ≤ m →
    ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∀ C ≥ C₀,
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
    k.level = n → (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    let h := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.rowSample θ i s)
    let f := fun (θ : P.box) i s => (P.right θ.val θ.property).f (A.sample θ i s)
    (∀ θ, stationBoundedAxesOn N b G (h θ)) →
    StationVaryArray S P N R h → StationVaryArray S P N R f →
    ∀ {w : Field x} {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (Z : StationSharpRows D W β Y),
    D.σ = stationReaderWidth k b/2 →
    (∀ θ, (W θ).approximationError ≤ pilotDecay N 6) → D.approximationError ≤ pilotDecay N 6 →
    ∀ (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
      (hx : x.θ.boundary = sh.boundary sectors basis) (mask : Mask) (r : Record) (hr : r ∈ T.records),
    ‖(T.estimate r).val-β.val‖ ≤ pilotDecay N (31/8) →
    Nonempty (StationEquatorFamily (P.D (T.estimate r).val)) →
    (∀ i, rowEnabled T D.date D.allow mask r i →
      let g := fun j : AxisIndex ↥(A.layout.group i) => dilate L⁻¹ (D.sources r i j.1 j.2).axis
      stationSynthesisBound g m ∧
      ∀ u : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, u j • g j)
        ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*((N:ℝ)/b)^l*Real.sqrt ((N:ℝ)/b)*Real.sqrt (∑ j, (u j)^2)) →
    ∀ U : ℝ → Unitary Y Y, StationSolution (Z.readerDrive sh sectors basis hx mask r) T.finish U →
    let ε := (Real.sqrt k.cols)⁻¹
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ Z.inputs,
      ‖U P.time (Z.written v) - q • Z.received mask r hr v‖ ≤
        ((stationEnabledRows D mask r hr).length:ℝ)*(K*ε^3) := by
  obtain ⟨d,hd,K₁,hK₁,velocity⟩ := stationReaderVelocity hF hS hτ
  refine ⟨min d e.small,lt_min hd e.positive.2.1,?_⟩
  intro χ hχ p b B ht hSize c₀ H V I hI P n hn γ G R m hγ hG hR hm
  have hb := B.spans.1
  obtain ⟨J,hJ,hVelocity⟩ := velocity B (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).1)
  have hSmall (θ : P.box) : xNorm 6 (energyData c (P.z θ.val)) < e.small :=
    (lt_min_iff.mp (hSize θ.val θ.property)).2
  let M := max (max (K₁*m) (G+1)) (max γ (2*(n:ℝ)+1))
  have hRaw : K₁*m ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hIdeal : G+1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM : 1 ≤ M := by linarith only [hIdeal,hG]
  have hRestore : M ≤ Real.sqrt 2*M :=
    le_mul_of_one_le_left (zero_le_one.trans hM) (Real.one_le_sqrt.mpr (by norm_num))
  have hLevel : 2*(n:ℝ)+1 ≤ Real.sqrt 2*M :=
    (le_max_right γ _).trans ((le_max_right _ _).trans hRestore)
  have hWidth : γ ≤ Real.sqrt 2*M :=
    (le_max_left γ _).trans ((le_max_right _ _).trans hRestore)
  obtain ⟨U₀,hU₀,L₀,hL₀,K,hK,hSwitched⟩ :=
    stationReaderSwitched hn (zero_le_one.trans hM) (hM.trans hRestore) hLevel
  have hL : 1 ≤ L₀ := hM.trans (hRestore.trans hL₀)
  have hCap : 1 ≤ L₀+1 := by linarith only [hL]
  refine ⟨L₀+1,hCap,K,hK,?_⟩
  intro C hC
  filter_upwards [stationReaderLists hF hS hb hγ hG hR hIdeal,
    stationReaderScale hb hγ hWidth (hM.trans (hRestore.trans hU₀)) hL,
    stationReaderWindow B hτ ht (hCap.trans hC),
    stationReaderError hb hK₁ hR (mul_nonneg (zero_le_one.trans hJ) hm) hγ hM]
    with N hLists hScale hWindow hError
  intro k A hLev hRows hCols h f hAxes hVary hVary' w L C₅ E T D W β Y Z
    hσ hW hD sh sectors basis hx mask r hr hGood hEquator hGraph U hU ε
  obtain ⟨hN,window⟩ := hWindow
  obtain ⟨hSpan,hInterior⟩ := window V I hI D r hr
  have hω : 0 ≤ (N:ℝ)/b := div_nonneg (Nat.cast_nonneg _) hb.le
  have ha : 0 < b/(N:ℝ)^2 := div_pos hb (sq_pos_of_pos (Nat.cast_pos.mpr hN))
  have hD₁ : D.approximationError ≤ 1 := hD.trans (by
    simpa [pilotDecay] using pilotDecay_antitone hN (α := 0) (β := 6) (by norm_num))
  have hScale' := hScale k A.layout.rows hRows hCols
  rw [← hσ] at hScale'
  obtain ⟨hε,hε₁,hε₂,hTime,hLinear,hCubic,hδ,hδν,hν,hHalf,hνε,hCount,hLog⟩ := hScale'
  obtain ⟨hu,hv,ha₀,ha₁,hb₀,hb₁,writer,reader,dates⟩ :=
    hLists D W Z.scale hRows hCols hSmall hAxes hVary hVary' hW hD r hr β hGood
  obtain ⟨_,_,hPosition,hDifference⟩ := hError (norm_nonneg _) hGood
  let ideal (θ : P.box) (j : AxisIndex A.layout.Ports) := h θ j.1 j.2
  apply hSwitched Z hLev sh sectors basis hx mask r hr U hU hC hω hε hε₁ hε₂
    hTime hLinear hCubic hδ hδν hν hHalf hνε N hCount hLog (ideal β) (ideal (T.estimate r))
  intro i hi
  obtain ⟨hNorm,hEnergy⟩ := hGraph i hi
  obtain ⟨taylor,hy,hy',hRef,hV,hDiff,hDerivative⟩ :=
    hVelocity V I hI D r hr hEquator i Z.scale hω hm hD₁ ha (hInterior i)
      hNorm hEnergy β hRaw hSpan hPosition hDifference
  exact ⟨taylor,hu,hv,ha₀,ha₁,hb₀,hb₁,hy,hy',writer,reader,dates,⟨hRef,hV,hDiff⟩,hDerivative⟩

end QG.Scalar.Measurements.Stations
