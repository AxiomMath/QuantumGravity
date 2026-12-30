import QG.Scalar.Fields.Flight.Instruments.FlightBandMark
import QG.Scalar.Fields.Flight.Instruments.FlightMarkEntry
import QG.Scalar.Fields.Flight.Instruments.FlightWriterInputs
import QG.Scalar.Fields.Flight.Instruments.FlightWriterStock
import QG.Scalar.Fields.Flight.Instruments.FlightWriterColumns

/-! Uniform physical mark extraction on the encoded message ball.
The same calibrated frame works for all triples at each date. -/

noncomputable section

open Filter Set Metric
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Recognition Witness
open Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationRows
open Canonical.InstalledSupply (ladderAt)
open QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 4800000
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
theorem flight_writer_marks {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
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
      let u := fun v => O l i (3*(W l i).σ) (bare l i v)
      let g := fun j : AxisIndex k.Ports => (V β.val β.property).f (U.sample β j.1 j.2)
      ∃ L : Canonical.MarkRead.Frame w k l (fun j s => held S P β l t (U.sample β j s))
          (atMarkDisk (w := w) (S := S) (θ := β) (L := l) t),
        ∀ q : Mask, ∀ hq : q.card = 3,
          ∃ read : Canonical.MarkRead.Read L (W l i).lab E q (markAlgebra (W l i) t q),
            ∀ T : Columns x.H (k.Ports → ℕ),
            (∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
              (w.freeΦ (g (j,false))) (w.freeΦ (g (j,true))) j) →
            ∀ H : StationColumnFactor T (survivorMarkIndex k q),
            ∀ X : Op (Logical k), ‖X‖ ≤ 1 →
              let X₀ := H.split.left.pull ((band q hq).split.left.pull X)
              ∀ v : k.Message.E, ‖v‖ ≤ 1 → ∀ p : k.Message.E, ‖p‖ ≤ 1 →
                ‖⟪v,(W l i).readAt t (read.checked.inner.pull X) p⟫_ℂ -
                  ⟪u v,Q.left.pull X₀ (u p)⟫_ℂ‖ ≤ ε := by
  intro P bare Z hZ hIn ε hε
  obtain ⟨D₀,hD₀,hCut⟩ := flight_writer_stock lines hτ V I hI a F basis hx hD hd
    Q hl η θ θ W R write hQ hStock hη hRaw
  obtain ⟨⟨Z₀,hZ₀,hOut⟩,hWriter⟩ := flight_writer_columns hΦ lines hτ V I hI a F basis hx
    hD hd Q hl η hM₁ B.spans.1 hD₀ hN hC₀ θ θ W R hQ hη hRaw hp hCut O hO Z hZ
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨_,_,_,_,hFrame,_⟩ := fit (fun _ => ∅) (by simp) (by simp)
  let masks := {q : Mask // q.card = 3}
  have hEach (q : masks) := (flight_band_mark A hc fit lines V hV I hI a F basis hx
    U hS hAxes hVary E hC Q q.val q.property (band q.val q.property) hZ₀).choose_spec.2 δ hδ
  filter_upwards [hWriter δ hδ,eventually_all.mpr hEach] with l hw hBand i t ht
  intro β u g
  let L₀ := W l i
  have hs : 0 < L₀.σ := L₀.length.2.2.1.1
  have hEnd : 3*L₀.σ ∈ Icc (0:ℝ) (3*L₀.σ) := right_mem_Icc.mpr (by positivity)
  have ht₀ : t ∈ Icc 0 P.time := ⟨hEnd.1.trans ht.1,ht.2⟩
  have ht' : t ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans ht₀.1,ht.2.trans (show τ/2 ≤ τ by linarith only [hτ])⟩
  obtain ⟨L,_⟩ := hFrame V hV I hI U β (hAxes β).1 l (hl l i) ⟨t,ht'⟩
  refine ⟨L,?_⟩
  intro q hq
  obtain ⟨read,H,J,hJ,hTest⟩ := hBand ⟨q,hq⟩ β t ht₀ L L₀
  refine ⟨read,?_⟩
  intro T hT G₀ X hX X₀ v hv p hp'
  let Y₀ := H.field.split.left.pull ((band q hq).split.left.pull X)
  obtain ⟨hRead,hMeet⟩ := hTest X hX
  have hPull : pullOp J Y₀ = X₀ :=
    flight_mark_pull (hAxes β).1 hJ hT H.field G₀ ((band q hq).split.left.pull X)
  have hY : ‖Y₀‖ ≤ 1 := (pullNorm H.field.split.left.toOperation _).trans
    ((pullNorm (band q hq).split.left.toOperation _).trans hX)
  have hv' := hIn l i v hv
  have hp'' := hIn l i p hp'
  have hMarked := (hMeet _ (hOut l i _ hEnd _ hp'').1).2
  rw [hRead,← hPull]
  have e₀ := flight_mark_entry L₀ t (R l i) Q (hQ l i) (r l i) (hr l i) Y₀ hY
    (Q.left.pull (pullOp J Y₀)) (O l i (3*L₀.σ)) v p hv hp' (ε := δ)
    (hw i _ hv' _ hEnd).1 (hw i _ hp'' _ hEnd).1 hMarked
  exact e₀.trans (by dsimp only [δ]; linarith)

end QG.Scalar.Fields
