import QG.Scalar.Measurements.Stations.Recovery.StationTerminalColumns
import QG.Scalar.Fields.Flight.Instruments.FlightTrial

/-! Uniform occupied physical branches on the actual terminal stops. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations Fields
open ScalarModel.Stations (Record groupAt probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

private theorem uniformTerminalSettings {p : ℝ → Prop}
    (h : ∀ α : ℝ → Type, (∀ l, α l → ¬p l) → ∀ᶠ l in atTop, ∀ _ : α l, False) :
    ∀ᶠ l in atTop, p l := by
  filter_upwards [h (fun l => PLift (¬p l)) (fun _ i => i.down)] with l hl
  exact of_not_not (fun hn => hl ⟨hn⟩)

/-- A single dilation threshold at fixed array size covers every member,
mask, recorded branch and pair of ordinary solutions. Each phase is common
to all message inputs. -/
theorem stationTerminalLimit {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f)
    (E : ℝ)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (design : Canonical.PilotSettings.Design) {h₀ : ℝ → ℝ} (hh : probeShape h₀)
    (costs : PilotGrazingInstalledCosts)
    {D₀ : Set Amp} (hD₀ : IsCompact (ampLp '' D₀)) (hd₀ : ∀ f ∈ D₀, Amplitude f) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} (_ : 0 < N) {k : Scale N} {U : Slots P k}
      {C₀ : ℝ} (_ : 1 ≤ C₀) {C₅ : Encoder} {M : Code k C₅}
      {K Y : Hilbert} (Q : Split x.H K Y)
      (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
      (read : ∀ r : Finset Record, Op (StationEquipment U.layout.Ports U.layout.Keys
        (Canonical.StationRows.Group k U.layout.rows) (StationReaderSlot r)) → Op Y)
      (enter : Between k.Message Y), StationAngularTransport S P K₀ →
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
    ∀ (hl : 0 < l) (β : P.box) (W : Writer w S P U M β l C₀)
      (T : PilotPlan w P N l C₀) (L : Reader w S U T) (r : ↥T.records) (mask : Mask)
      {J₁ J₂ : Hilbert} (R₁ : Split W.lab.H J₁ Y) (R₂ : Split L.lab.H J₂ Y),
    (∀ X, Q.left.pull X = R₁.left.pull (W.lab.split.left.pull X)) →
    (∀ X, Q.left.pull X = R₂.left.pull (L.lab.split.left.pull X)) →
    (∀ j, FlightStockProgram (stationWriterFlagKey k) W.T (groupAt k j none) j
        ⌊C₀*k.m/k.s⌋₊ write hl W.lab R₁ (W.V j)) →
    (∀ j, FlightStockProgram (stationReaderFlagKey U.layout) (L.frame r.val j)
        (U.layout.group j) j ⌊C₀*k.cols⌋₊ (read T.records) hl L.lab R₂
        (L.programV mask r.val j)) →
    W.approximationError ≤ E → L.approximationError ≤ E →
    (∀ j u, let f := dilate l⁻¹ (W.sources j u).axis
      f ∈ D ∧ FlightZeroMean f) →
    (∀ i j u, let f := dilate l⁻¹ (L.sources r.val i j u).axis
      f ∈ D ∧ FlightZeroMean f) →
    StationPulseBounds W.h W.σ M₀ → StationPulseBounds L.h L.σ M₀ →
    ∀ G H : ℝ → Unitary Y Y,
    StationSolution (fun s => ∑ j, R₁.left.pull
      (stationWriterCommand a F basis hx W β hl j s)) 0 G →
    StationSolution (fun s => ∑ j, R₂.left.pull
      (∑ k, stationReaderCommand a F basis hx L β hl r.val mask (j,k) s)) T.finish H →
    ∀ U₀ : ∀ i q, Fin (T.arms i q).P → ℝ → Unitary x.H x.H,
    (∀ i q, StationPilotPath S T β i q (U₀ i q)) →
    T.design = design → T.h₀ = h₀ →
    (∀ i q, FlightPilotAxes T D₀ i q) →
    (∀ i q, pairedFlight S T i q) →
    (∀ i q, ∀ {y p u date E}, T.sites i q = .grazing y p u date E → ∀ side,
      GrazingTensorHigh (E side) (T.K i) costs.high ∧
      GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
    AuthorizedSwitchTraces T → (∀ i q, T.authorized i q) →
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : k.Message.E, ‖v‖ = 1 →
      ‖stationTerminalBranch L W Q R₁ R₂ mask r (enter v) -
        φ • stationOrdinaryTrial Q T (fun i q j => U₀ i q j (T.arms i q).stop) r.val
          (H P.time) (G (3*W.σ)) (enter v)‖ ≤ ε := by
  intro P N hN k U C₀ hC C₅ M K Y Q write read enter hTransport ε hε
  apply uniformTerminalSettings
  intro α hBad
  simp only [not_forall] at hBad
  choose hl β W T L r mask J₁ J₂ R₁ R₂ h₁ h₂ hw hr hwE hrE dw dr pw pr G H
    hG hH U₀ hU hdsg hShape hAxes hp hBank hTr he hFailure using hBad
  let V := enter '' Metric.closedBall 0 1
  have hV : IsCompact V := (isCompact_closedBall _ _).image enter.continuous
  have h := flight_trial hΦ lines hτ A I hI a F basis hx hD hd Q hl E hM₀ hb hK₀
    design hh costs hD₀ hd₀ hN hC β β W T L (fun l i => (r l i).val) mask R₁ R₂
    write read h₁ h₂ hw hr (fun l i => (r l i).property) hwE hrE dw dr pw pr
    G H hG hH hTransport U₀ hU hdsg hShape hAxes hp hBank hTr he V hV ε hε
  filter_upwards [h] with l hLimit i
  have hσ := (W l i).length.2.2.1.1
  obtain ⟨φ,hφ,hColumn⟩ := hLimit i (3*(W l i).σ) (right_mem_Icc.mpr (by positivity))
    P.time (right_mem_Icc.mpr (T l i).limits.2.1.le)
  refine hFailure l i ⟨φ,hφ,fun v hv => hColumn _ ⟨v,?_,rfl⟩⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using hv.le

end QG.Scalar.Measurements.Stations
