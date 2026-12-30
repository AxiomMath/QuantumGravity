import QG.Scalar.Measurements.Stations.Readout.StationMarkPhysical
import QG.Scalar.Measurements.Stations.Optics.StationLaunchLabels
import QG.Scalar.Measurements.Stations.StationLaunchTrial
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalLimit
import QG.Scalar.Measurements.Stations.Readout.StationMarkAxes
import QG.Scalar.Measurements.Stations.Readout.StationReaderEnergy

/-! The physical marked channel comparison on actual launch rows. -/

noncomputable section

open Filter Set Metric
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Recognition Witness
open Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationRows
open QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open private uniformTerminalSettings from QG.Scalar.Measurements.Stations.Recovery.StationTerminalLimit
open private launchTrial_eventually from QG.Scalar.Measurements.Stations.StationLaunchTrial

variable {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ cap C : ℝ} {p : Param} {B : SeedBox e hχ b τ p}
    (A : StationProbeBox B cap) {hτ : 0 < τ} (hc : cap ≤ stationSphericalCap e hτ)
    (fit : StationFittedMarks w S B hτ)
    (lines : ∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B K)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)

variable {N : ℕ} {k : Scale N} {G M M₀ : ℝ} (U : Slots (B.prior hτ V I hI) k)
    (hS : StationAngularTransport S (B.prior hτ V I hI) M)
    (hAxes : ∀ θ : (B.prior hτ V I hI).box, ScalarModel.Stations.boundedAxes k b G
      (fun i j => (V θ.val θ.property).f (U.sample θ i j)))
    (hVary : StationVaryArray S (B.prior hτ V I hI) N M₀
      (fun θ i j => (V θ.val θ.property).f (U.sample θ i j)))

include A hc fit lines hV hx hS hAxes hVary in
private theorem stationMarkLimit_compact {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {C₅ : Encoder} (E : Code k C₅) (hC : FiveCode C₅) (hN : 0 < N)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {I₀ Y : Hilbert} (Q : Split x.H I₀ Y)
    (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
    (enter : Between k.Message Y) (η : ℝ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (band : ∀ q : Mask, q.card = 3 → StationBandRead C₅ k q) :
    let P := B.prior hτ V I hI
    ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ (hl : 0 < l) (β : P.box) (W : Writer w S P U E β l C₀) {K : Hilbert} (R : Split W.lab.H K Y),
    (∀ X, Q.left.pull X = R.left.pull (W.lab.split.left.pull X)) →
    (∀ j, FlightStockProgram (stationWriterFlagKey k) W.T (ScalarModel.Stations.groupAt k j none)
      j ⌊C₀*k.m/k.s⌋₊ write hl W.lab R (W.V j)) →
    W.approximationError ≤ η →
    (∀ j s, let f := dilate l⁻¹ (W.sources j s).axis
      f ∈ D ∧ FlightZeroMean f) →
    StationPulseBounds W.h W.σ M₁ →
    ∀ O : ℝ → Unitary Y Y, StationSolution (fun s => ∑ j, R.left.pull
      (stationWriterCommand a F basis hx W β hl j s)) 0 O →
    (∃ r : K.E, ‖r‖ = 1 ∧ ∀ v, enter v = R.pair (W.lab.split.pair x.o (W.encoded v)) r) →
    ∀ t ∈ Icc (3*W.σ) P.time,
    let g := fun j : AxisIndex k.Ports => (V β.val β.property).f (U.sample β j.1 j.2)
    ∃ Z : Columns x.H (k.Ports → ℕ),
      (∀ j s n (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (j,s))).operator (Z.V n v)
        (stationMomentStep s (n j) true • Z.V (changeNumber n j (n j+1)) v +
         stationMomentStep s (n j) false • Z.V (changeNumber n j (n j-1)) v)) ∧
      ∃ L : Canonical.MarkRead.Frame w k l (fun j s => held S P β l t (U.sample β j s))
        (atMarkDisk (w := w) (S := S) (θ := β) (L := l) t),
      ∀ q : Mask, ∀ hq : q.card = 3,
        ∃ read : Canonical.MarkRead.Read L W.lab E q (markAlgebra W t q),
          ∀ H : StationColumnFactor Z (survivorMarkIndex k q), ∀ input : Iso k.Message Y,
          (∀ v, input v = enter v) →
          let full : Pull k.Message (Logical k) := fun X => isometry input
            (pullOp (O (3*W.σ)) (Q.left.pull (H.split.left.pull ((band q hq).split.left.pull X))))
          ErrorLE (W.readAt t ∘ read.checked.inner.pull) full ε := by
  intro P D hD hd ε hε
  apply uniformTerminalSettings
  intro α hBad
  simp only [not_forall] at hBad
  choose hl β W K R hQ hStock hη hRaw hPulse O hO hInput t ht hFail using hBad
  choose r hr hEnter using hInput
  let inputs := enter '' Metric.closedBall 0 1
  have hInputs : IsCompact inputs := (isCompact_closedBall _ _).image enter.continuous
  have hContains (l : ℝ) (i : α l) (v : k.Message.E) (hv : ‖v‖ ≤ 1) :
      (R l i).pair ((W l i).lab.split.pair x.o ((W l i).encoded v)) (r l i) ∈ inputs :=
    ⟨v, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hv), hEnter l i v⟩
  have hPhysical := stationMarkPhysical A hc fit lines V hV I hI a F basis hx U hS hAxes hVary
    hΦ E hC hN hC₀ hD hd Q hl η hM₁ β W R write hQ hStock hη hRaw hPulse O hO r hr band
    inputs hInputs hContains ε hε
  filter_upwards [hPhysical] with l hAt i
  obtain ⟨L, hRead⟩ := hAt i (t l i) (ht l i)
  obtain ⟨Z, hLadder, hScaled⟩ := stationMarkOrdinary a F basis hx w
    (fun j : AxisIndex k.Ports => (V (β l i).val (β l i).property).f (U.sample (β l i) j.1 j.2))
    (hAxes (β l i)).1
  apply hFail l i
  refine ⟨Z, hScaled, L, fun q hq => ?_⟩
  obtain ⟨read, hComparison⟩ := hRead q hq
  exact ⟨read, fun H input hIdentity =>
    hComparison Z hLadder H input (fun v => (hIdentity v).trans (hEnter l i v))⟩


include A hc fit lines hV hx hS hAxes hVary in
/-- At a fixed split and array size, the complete marked comparison
holds uniformly on the actual writer rows. The graph tolerance is
chosen after dilation and before the writer and mark choices. -/
theorem stationMarkLimit {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (hLin : Canonical.Linearizes e S) (hcap : cap ≤ min e.small (e.time/τ))
    {C₅ : Encoder} (E : Code k C₅) (hC : FiveCode C₅) (hN : 0 < N)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {I₀ Y : Hilbert} (Q : Split x.H I₀ Y)
    (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
    (enter : Between k.Message Y) (η : ℝ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (band : ∀ q : Mask, q.card = 3 → StationBandRead C₅ k q) :
    let P := B.prior hτ V I hI
    let rows := fun (β : P.box) j s => (V β.val β.property).f (U.rowSample β j s)
    ∀ {M₂ : ℝ}, StationVaryArray S P N M₂ rows →
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ hl : 0 < l, ∃ ξ > (0:ℝ),
    ∀ (β : P.box) (W : Writer w S P U E β l C₀) {K : Hilbert} (R : Split W.lab.H K Y),
    (∀ X, Q.left.pull X = R.left.pull (W.lab.split.left.pull X)) →
    (∀ j, FlightStockProgram (stationWriterFlagKey k) W.T (ScalarModel.Stations.groupAt k j none)
      j ⌊C₀*k.m/k.s⌋₊ write hl W.lab R (W.V j)) →
    W.approximationError ≤ η →
    (∀ j s, ∃ f : Amp, StationLaunchGraph c ξ f (rows β j s) ∧ FlightZeroMean f ∧
      (W.sources j s).axis = dilate l ((S [(P.z β.val,2*W.σ)]).direct f)) →
    StationPulseBounds W.h W.σ M₁ →
    ∀ O : ℝ → Unitary Y Y, StationSolution (fun s => ∑ j, R.left.pull
      (stationWriterCommand a F basis hx W β hl j s)) 0 O →
    (∃ r : K.E, ‖r‖ = 1 ∧ ∀ v, enter v = R.pair (W.lab.split.pair x.o (W.encoded v)) r) →
    ∀ t ∈ Icc (3*W.σ) P.time,
    let g := fun j : AxisIndex k.Ports => (V β.val β.property).f (U.sample β j.1 j.2)
    ∃ Z : Columns x.H (k.Ports → ℕ),
      (∀ j s n (v : Z.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (j,s))).operator (Z.V n v)
        (stationMomentStep s (n j) true • Z.V (changeNumber n j (n j+1)) v +
         stationMomentStep s (n j) false • Z.V (changeNumber n j (n j-1)) v)) ∧
      ∃ L : Canonical.MarkRead.Frame w k l (fun j s => held S P β l t (U.sample β j s))
        (atMarkDisk (w := w) (S := S) (θ := β) (L := l) t),
      ∀ q : Mask, ∀ hq : q.card = 3,
        ∃ read : Canonical.MarkRead.Read L W.lab E q (markAlgebra W t q),
          ∀ H : StationColumnFactor Z (survivorMarkIndex k q), ∀ input : Iso k.Message Y,
          (∀ v, input v = enter v) →
          let full : Pull k.Message (Logical k) := fun X => isometry input
            (pullOp (O (3*W.σ)) (Q.left.pull (H.split.left.pull ((band q hq).split.left.pull X))))
          ErrorLE (W.readAt t ∘ read.checked.inner.pull) full ε := by
  intro P rows M₂ hVaryRows ε hε
  have hValid (β : P.box) (j : U.layout.Ports) (s : Bool) : Amplitude (rows β j s) :=
    ((V β.val β.property).norm _ (U.rowShape β j s).1.1).1
  obtain ⟨compactRows, hCompact, hCompactValid, hLabels⟩ :=
    stationLaunchLabels hΦ hLin A hτ hcap V I hI hValid hVaryRows
  have hAfter := launchTrial_eventually hCompact hCompactValid (fun D hD hd =>
    stationMarkLimit_compact A hc fit lines V hV I hI a F basis hx U hS hAxes hVary
      hΦ E hC hN hC₀ Q write enter η hM₁ band D hD hd ε hε)
  filter_upwards [hAfter] with l hAt
  intro hl
  obtain ⟨ξ, hξ, hClose⟩ := hLabels l hl
  refine ⟨ξ, hξ, ?_⟩
  intro β W K R hQ hStock hη hLaunch hPulse O hO hEnter t ht
  let raw (j : U.layout.Ports) (s : Bool) := dilate l⁻¹ (W.sources j s).axis
  have hUndo (f : Amp) : dilate l⁻¹ (dilate l f) = f := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hl) f
  have hNear (j : U.layout.Ports) (s : Bool) :
      Amplitude (raw j s) ∧ FlightZeroMean (raw j s) ∧
        ∃ f ∈ compactRows, normAmp (raw j s - f) ≤ l⁻¹ := by
    obtain ⟨f, hGraph, hMean, hSource⟩ := hLaunch j s
    simp only [raw, hSource, hUndo]
    exact hClose β _ (Ioo_subset_Icc_self (stationWriter_inside W)) j s f hGraph hMean
  let axes := range (fun p : U.layout.Ports × Bool => raw p.1 p.2)
  obtain ⟨D, hD, hRun⟩ := hAt axes (finite_range _) (by
    rintro _ ⟨⟨j,s⟩,rfl⟩
    exact ⟨(hNear j s).1, (hNear j s).2.2⟩)
  have hRaw (j : U.layout.Ports) (s : Bool) : raw j s ∈ D ∧ FlightZeroMean (raw j s) :=
    ⟨hD (mem_range_self (j,s)), (hNear j s).2.1⟩
  exact hRun hl β W R hQ hStock hη hRaw hPulse O hO hEnter t ht

end QG.Scalar.Measurements.Stations
