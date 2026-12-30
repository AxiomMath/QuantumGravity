import QG.Scalar.Fields.Flight.Instruments.FlightWriterMarks
import QG.Scalar.Fields.Flight.Instruments.FlightWriterInputs
import QG.Scalar.Fields.Flight.Instruments.FlightCalibratedWriter
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Scalar.Measurements.Stations.Recovery.StationChronology
import QG.Scalar.Measurements.Stations.Readout.StationMarkAxes

/-! Complete marked channel comparisons for physical and calibrated writers. -/

noncomputable section

open Filter Set Metric
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Recognition Witness
open Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationRows
open Canonical.InstalledSupply (ladderAt)
open QG.Scalar.Fields
open QG.Scalar.Records (completeError_le_entries postChannel postChannel_pull)
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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
/-- The uniform physical mark entries control the complete channel error. -/
theorem stationMarkPhysical {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {C₅ : Encoder} (E : Code k C₅) (hC : FiveCode C₅) (hN : 0 < N)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {D : Set Amp} (hD : IsCompact (ampLp '' D))
    (hd : ∀ f ∈ D, Amplitude f)
    {I₀ Y : Hilbert} (Q : Split x.H I₀ Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (η : ℝ)
    {M₁ : ℝ} (hM₁ : 0 < M₁)
    (θ : ∀ l, α l → (B.prior hτ V I hI).box)
    (W : ∀ l i, Writer w S (B.prior hτ V I hI) U E (θ l i) l C₀)
    {K : ∀ l, α l → Hilbert} (R : ∀ l i, Split (W l i).lab.H (K l i) Y)
    (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
    (hQ : ∀ l i X, Q.left.pull X = (R l i).left.pull ((W l i).lab.split.left.pull X))
    (hStock : ∀ l i j, FlightStockProgram (stationWriterFlagKey k) (W l i).T
      (ScalarModel.Stations.groupAt k j none) j ⌊C₀*k.m/k.s⌋₊ write (hl l i) (W l i).lab (R l i) ((W l i).V j))
    (hη : ∀ l i, (W l i).approximationError ≤ η)
    (hRaw : ∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
      f ∈ D ∧ FlightZeroMean f)
    (hp : ∀ l i, StationPulseBounds (W l i).h (W l i).σ M₁)
    (O : ∀ l, α l → ℝ → Unitary Y Y)
    (hO : ∀ l i, StationSolution (fun s => ∑ j, (R l i).left.pull
      (stationWriterCommand a F basis hx (W l i) (θ l i) (hl l i) j s)) 0 (O l i))
    (r : ∀ l i, (K l i).E) (hr : ∀ l i, ‖r l i‖ = 1)
    (band : ∀ q : Mask, q.card = 3 → StationBandRead C₅ k q) :
    let P := (B.prior hτ V I hI)
    let bare := fun l i v => (R l i).pair ((W l i).lab.split.pair x.o ((W l i).encoded v)) (r l i)
    ∀ Z : Set Y.E, IsCompact Z → (∀ l i v, ‖v‖ ≤ 1 → bare l i v ∈ Z) →
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ t ∈ Icc (3*(W l i).σ) P.time,
      let β := θ l i
      let g := fun j : AxisIndex k.Ports => (V β.val β.property).f (U.sample β j.1 j.2)
      ∃ L : Canonical.MarkRead.Frame w k l (fun j s => held S P β l t (U.sample β j s))
          (atMarkDisk (w := w) (S := S) (θ := β) (L := l) t),
        ∀ q : Mask, ∀ hq : q.card = 3,
          ∃ read : Canonical.MarkRead.Read L (W l i).lab E q (markAlgebra (W l i) t q),
            ∀ T : Columns x.H (k.Ports → ℕ),
            (∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
              (w.freeΦ (g (j,false))) (w.freeΦ (g (j,true))) j) →
            ∀ H : StationColumnFactor T (survivorMarkIndex k q),
            ∀ input : Iso k.Message Y, (∀ v, input v = bare l i v) →
              let full : Pull k.Message (Logical k) := fun X => isometry input
                (pullOp (O l i (3*(W l i).σ)) (Q.left.pull
                  (H.split.left.pull ((band q hq).split.left.pull X))))
              ErrorLE ((W l i).readAt t ∘ read.checked.inner.pull) full ε := by
  intro P bare Z hZ hIn ε hε
  let d := (Fintype.card k.Data : ℝ)^2
  have hdPos : 0 < d := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  let δ := ε / d
  have hδ : 0 < δ := div_pos hε hdPos
  have hMarks := flight_writer_marks A hc fit lines V hV I hI a F basis hx U hS hAxes hVary
    hΦ E hC hN hC₀ hD hd Q hl η hM₁ θ W R write hQ hStock hη hRaw hp O hO r hr band Z hZ hIn δ hδ
  filter_upwards [hMarks] with l hMark i t ht β g
  obtain ⟨L, hL⟩ := hMark i t ht
  refine ⟨L, ?_⟩
  intro q hq
  obtain ⟨read, hRead⟩ := hL q hq
  refine ⟨read, ?_⟩
  intro T hT H input hInput full
  obtain ⟨writer, hWriter⟩ := stationReadAt_channel (W l i) t
  let native := postChannel writer read.checked.inner
  let field := postChannel Q.left (postChannel H.split.left (band q hq).split.left)
  let evolution := postChannel (rotation (O l i (3*(W l i).σ))) field
  let ordinary := process evolution input
  have hNative (X : Op (Logical k)) :
      native.pull X = (W l i).readAt t (read.checked.inner.pull X) := by
    exact hWriter _
  have hOrdinary (X : Op (Logical k)) : ordinary.pull X = full X := by
    change isometry input (evolution.pull X) = _
    simp only [evolution, field, postChannel_pull, rotationPull, full]
  have hEntry (X : Op (Logical k)) (j j' : k.Data) :
      ⟪ket j, ordinary.pull X (ket j')⟫_ℂ =
        ⟪O l i (3*(W l i).σ) (bare l i (ket j)), Q.left.pull
          (H.split.left.pull ((band q hq).split.left.pull X))
          (O l i (3*(W l i).σ) (bare l i (ket j')))⟫_ℂ := by
    change ⟪ket j, sandwich input.toContinuousLinearMap (evolution.pull X) (ket j')⟫_ℂ = _
    rw [sandwichEntry]
    simp only [evolution, field, postChannel_pull, rotationInner,
      LinearIsometry.coe_toContinuousLinearMap, hInput]
  have hKet (j : k.Data) : ‖(ket j : k.Message.E)‖ ≤ 1 :=
    ((EuclideanSpace.basisFun k.Data ℂ).norm_eq_one j).le
  refine ⟨native, ordinary, fun X => ⟨(hNative X).symm, (hOrdinary X).symm⟩, ?_⟩
  calc
    _ ≤ d * δ := completeError_le_entries native ordinary (fun j j' X hX => by
      rw [sub_apply, inner_sub_right, hNative, hEntry]
      exact hRead T hT H X hX (ket j) (hKet j) (ket j') (hKet j'))
    _ = ε := mul_div_cancel₀ ε hdPos.ne'

include A hc fit lines hV hx hS hAxes hVary in
/-- The fixed battery split supplies compact bare inputs and the scaled ladder. -/
theorem stationMarkBattery {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    {C₅ : Encoder} (E : Code k C₅) (hC : FiveCode C₅) (hN : 0 < N)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {D : Set Amp} (hD : IsCompact (ampLp '' D))
    (hd : ∀ f ∈ D, Amplitude f) {I₀ Y K : Hilbert} (Q : Split x.H I₀ Y)
    (D₀ : StationBatteryData (Fin k.s) Unit) {l₀ : ℝ} (h₀ : 0 < l₀)
    (R : Split (stationBatteryApparatus (ι := k.Ports) x D₀ (stationWriterFlagKey k) h₀).H K Y)
    (r : K.E) (hr : ‖r‖ = 1)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (η : ℝ)
    {M₁ : ℝ} (hM₁ : 0 < M₁) {σ : ℝ} {h : ℝ → ℝ}
    (hp : StationPulseBounds h σ M₁)
    (θ : ∀ l, α l → (B.prior hτ V I hI).box)
    (T : ∀ l, α l → OscFrame w k.Ports)
    (hwidth : let d := k.s*b/((N:ℝ)*k.m)
      d/C₀ ≤ 2*σ ∧ 2*σ ≤ C₀*d ∧ pulse h σ ∧ 3*σ < (B.prior hτ V I hI).time)
    (sources : ∀ l i, U.layout.Ports → Bool →
      Canonical.StationPlacement.CompactAxis (B.D (θ l i).val) S l (2*σ) σ)
    (hsite : ∀ l i j s, ∃ δ > (0:ℝ), ∀ t ∈ Icc (2*σ-σ) (2*σ+σ),
      t ∈ (B.D (θ l i).val).slab ∧ ∀ y ∈ (sources l i j s).footprint t,
        ball (t,y) δ ⊆ (B.D (θ l i).val).domain)
    (hRaw : ∀ l i j s, let f := dilate l⁻¹ (sources l i j s).axis
      f ∈ D ∧ FlightZeroMean f)
    (error : ∀ l, α l → ℝ) (hη : ∀ l i, error l i ≤ η)
    (hinstalled : ∀ l i, Canonical.StationSources.corrected b l (error l i)
      (fun j => held S (B.prior hτ V I hI) (θ l i) l (2*σ) (U.sample (θ l i) j.1 j.2))
      (fun j => U.layout.selected (fun z => (sources l i z j.2).axis) j.1) (axis (T l i)))
    {ref : Apparatus x}
    (P₀ : ∀ l i j, Central (w := w) ref (returnedGroup w S (B.z (θ l i).val) l (2*σ)
      (T l i) (ScalarModel.Stations.groupAt k j none)))
    (hscale : ∀ l i j, let scale := (N:ℝ)*k.m/(b*k.s)
      let gap := stationBeforeMean (P₀ l i j) - stationAfterMean (P₀ l i j)
      scale/C₀ ≤ gap ∧ gap ≤ C₀*scale)
    (band : ∀ q : Mask, q.card = 3 → StationBandRead C₅ k q) :
    let P := B.prior hτ V I hI
    let W := fun l i => stationCalibratedWriter U E (θ l i) (hl l i) (T l i)
      a F basis hx hC₀ hwidth (sources l i) (hsite l i) (error l i) (hinstalled l i)
      (P₀ l i) (hscale l i)
    (∀ l i X, Q.left.pull X = R.left.pull ((W l i).lab.split.left.pull X)) →
    ∀ O : ∀ l, α l → ℝ → Unitary Y Y,
    (∀ l i, StationSolution (fun s => ∑ j, R.left.pull
      (stationWriterCommand a F basis hx (W l i) (θ l i) (hl l i) j s)) 0 (O l i)) →
    let g := fun (β : P.box) (j : AxisIndex k.Ports) => (V β.val β.property).f (U.sample β j.1 j.2)
    ∃ Z : P.box → Columns x.H (k.Ports → ℕ),
      (∀ β j s n (v : (Z β).rem.E), Graph (w.freeΦ (Real.sqrt 2 • g β (j,s))).operator ((Z β).V n v)
        (stationMomentStep s (n j) true • (Z β).V (changeNumber n j (n j+1)) v +
         stationMomentStep s (n j) false • (Z β).V (changeNumber n j (n j-1)) v)) ∧
      ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ t ∈ Icc (3*σ) P.time,
        let β := θ l i
        ∃ L : Canonical.MarkRead.Frame w k l (fun j s => held S P β l t (U.sample β j s))
            (atMarkDisk (w := w) (S := S) (θ := β) (L := l) t),
          ∀ q : Mask, ∀ hq : q.card = 3,
            ∃ read : Canonical.MarkRead.Read L (W l i).lab E q (markAlgebra (W l i) t q),
              ∀ H : StationColumnFactor (Z β) (survivorMarkIndex k q),
              ∀ input : Iso k.Message Y,
              (∀ v, input v = R.pair ((W l i).lab.split.pair x.o ((W l i).encoded v)) r) →
              let full : Pull k.Message (Logical k) := fun X => isometry input
                (pullOp (O l i (3*σ)) (Q.left.pull (H.split.left.pull ((band q hq).split.left.pull X))))
              ErrorLE ((W l i).readAt t ∘ read.checked.inner.pull) full ε := by
  intro P W hQ O hO g
  let write := fun X => R.left.pull
    ((stationBatteryApparatus (ι := k.Ports) x D₀ (stationWriterFlagKey k) h₀).split.right.pull X)
  have hStock l i := flight_calibrated_writer_stock U E (θ l i) (hl l i) (T l i)
    a F basis hx hC₀ hwidth (sources l i) (hsite l i) (error l i) (hinstalled l i) (P₀ l i)
    (hscale l i) R write (fun _ => rfl)
  obtain ⟨D₁,hD₁,hIn⟩ := flight_writer_inputs x E D₀ h₀ R r
  have hMark := stationMarkPhysical A hc fit lines V hV I hI a F basis hx U hS hAxes hVary
    hΦ E hC hN hC₀ hD hd Q hl η hM₁ θ W (K := fun _ _ => K) (fun _ _ => R) write hQ hStock
    hη hRaw (fun _ _ => hp) O hO (fun _ _ => r) (fun _ _ => hr) band D₁ hD₁
  choose Z hZ hLadder using fun β : P.box => stationMarkOrdinary a F basis hx w (g β) (hAxes β).1
  refine ⟨Z,hLadder,?_⟩
  have hBare l i (v : k.Message.E) (hv : ‖v‖ ≤ 1) :
      R.pair ((W l i).lab.split.pair x.o ((W l i).encoded v)) r ∈ D₁ := by
    let gap j := stationBeforeMean (P₀ l i j) - stationAfterMean (P₀ l i j)
    have hb : 0 < b := B.spans.1
    have hgap (j) : 0 ≤ gap j := le_trans (by positivity) (hscale l i j).1
    exact hIn (writerBatteryData gap hgap) (hl l i) v hv
  intro ε hε
  filter_upwards [hMark hBare ε hε] with l hl' i t ht
  obtain ⟨L,hL⟩ := hl' i t ht
  refine ⟨L,fun q hq => ?_⟩
  obtain ⟨read,hread⟩ := hL q hq
  exact ⟨read,hread _ (hZ (θ l i))⟩

end QG.Scalar.Measurements.Stations
