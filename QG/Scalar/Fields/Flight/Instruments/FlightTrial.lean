import QG.Scalar.Fields.Flight.Instruments.FlightWriterColumns
import QG.Scalar.Fields.Flight.Instruments.FlightReaderColumns
import QG.Scalar.Fields.Flight.Instruments.FlightWriterStock
import QG.Scalar.Fields.Flight.Instruments.FlightReaderStock
import QG.Scalar.Fields.Flight.Instruments.FlightPilotProduct
import QG.Scalar.Fields.Flight.Instruments.FlightTrialColumn

/-! The whole physical word on a common stock, without hypotheses
on compactness of the reached columns or their inserted images. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationSources Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- Uniform at fixed array size over the installed settings, true marks,
authorized records, masks and both data stops. The phase is common to
the entire input set. -/
theorem flight_trial {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {C : ℝ}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (E : ℝ)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (design : Canonical.PilotSettings.Design) {h₀ : ℝ → ℝ} (hh : probeShape h₀)
    (costs : PilotGrazingInstalledCosts)
    {D₀ : Set Amp} (hD₀ : IsCompact (ampLp '' D₀)) (hd₀ : ∀ f ∈ D₀, Amplitude f) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} (_ : 0 < N) {k : Scale N} {U : Slots P k}
      {C₀ : ℝ} (_ : 1 ≤ C₀) {C₅ : Encoder} {M : Code k C₅}
      (θ β : ∀ l, α l → P.box)
      (W : ∀ l i, Writer w S P U M (θ l i) l C₀)
      (T : ∀ l, α l → PilotPlan w P N l C₀) (L : ∀ l i, Reader w S U (T l i))
      (q : ∀ l, α l → Record) (mask : ∀ l, α l → Mask)
      {J₁ J₂ : ∀ l, α l → Hilbert}
      (R₁ : ∀ l i, Split (W l i).lab.H (J₁ l i) Y)
      (R₂ : ∀ l i, Split (L l i).lab.H (J₂ l i) Y)
      (write : Op (StationEquipment k.Ports (Key k) (Fin k.s) Unit) → Op Y)
      (read : ∀ r : Finset Record, Op (StationEquipment U.layout.Ports U.layout.Keys
        (Canonical.StationRows.Group k U.layout.rows) (StationReaderSlot r)) → Op Y),
      (∀ l i X, Q.left.pull X = (R₁ l i).left.pull ((W l i).lab.split.left.pull X)) →
      (∀ l i X, Q.left.pull X = (R₂ l i).left.pull ((L l i).lab.split.left.pull X)) →
      (∀ l i j, FlightStockProgram (stationWriterFlagKey k) (W l i).T (groupAt k j none) j
        ⌊C₀*k.m/k.s⌋₊ write (hl l i) (W l i).lab (R₁ l i) ((W l i).V j)) →
      (∀ l i j, FlightStockProgram (stationReaderFlagKey U.layout) ((L l i).frame (q l i) j)
        (U.layout.group j) j ⌊C₀*k.cols⌋₊ (read (T l i).records) (hl l i)
        (L l i).lab (R₂ l i) ((L l i).programV (mask l i) (q l i) j)) →
      (∀ l i, q l i ∈ (T l i).records) →
      (∀ l i, (W l i).approximationError ≤ E) → (∀ l i, (L l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i r j u, let f := dilate l⁻¹ ((L l i).sources (q l i) r j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i, StationPulseBounds (W l i).h (W l i).σ M₀) →
      (∀ l i, StationPulseBounds (L l i).h (L l i).σ M₀) →
      ∀ G H : ∀ l, α l → ℝ → Unitary Y Y,
      (∀ l i, StationSolution (fun s => ∑ j, (R₁ l i).left.pull
        (stationWriterCommand a F basis hx (W l i) (β l i) (hl l i) j s)) 0 (G l i)) →
      (∀ l i, StationSolution (fun s => ∑ j, (R₂ l i).left.pull
        (∑ k, stationReaderCommand a F basis hx (L l i) (β l i) (hl l i)
          (q l i) (mask l i) (j,k) s)) (T l i).finish (H l i)) →
      StationAngularTransport S P K₀ →
      ∀ U₀ : ∀ l j i r, Fin ((T l j).arms i r).P → ℝ → Unitary x.H x.H,
      (∀ l j i r, StationPilotPath S (T l j) (β l j) i r (U₀ l j i r)) →
      (∀ l j, (T l j).design = design) → (∀ l j, (T l j).h₀ = h₀) →
      (∀ l j i r, FlightPilotAxes (T l j) D₀ i r) →
      (∀ l j i r, pairedFlight S (T l j) i r) →
      (∀ l j i r, ∀ {y p u date E}, (T l j).sites i r = .grazing y p u date E → ∀ side,
        GrazingTensorHigh (E side) ((T l j).K i) costs.high ∧
        GrazingTensorInfrared (E side) ((T l j).K i) costs.infrared) →
      (∀ l j, AuthorizedSwitchTraces (T l j)) → (∀ l j i r, (T l j).authorized i r) →
      ∀ V : Set Y.E, IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
        let W₀ := W l i
        let T₀ := T l i
        let O := L l i
        let z := P.z (β l i).val
        let r := q l i
        let m := mask l i
        let E₀ := fun s => stationPrefixIdleLift Q ((entrance w z l).trans (x.wait (l*s)))
        let Z := fun j q k => U₀ l i j q k (T₀.arms j q).stop
        ∀ s ∈ Icc 0 (3*W₀.σ), ∀ t ∈ Icc T₀.finish P.time,
          let X := flightDataRun w z W₀.lab (R₁ l i) l 0 W₀.U s
          let Y₀ := flightDataRun w z O.lab (R₂ l i) l T₀.finish (O.U m r) t
          let actual := unitaryOp Y₀ * unitaryOp (E₀ T₀.finish).symm * Q.left.pull (T₀.outcome r) *
            unitaryOp (E₀ T₀.ready) * unitaryOp X
          ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v ∈ V,
            ‖actual v - φ • stationOrdinaryTrial Q T₀ Z r (H l i t) (G l i s) v‖ ≤ ε := by
  intro P N hN k U C₀ hC C₅ M θ β W T L q mask J₁ J₂ R₁ R₂ write read
    h₁ h₂ hw hr hq hwE hrE dw dr pw pr G H hG hH hS U₀ hU hD' hShape hAxes hp hBank hTr he
    V hV ε hε
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨D₁,hD₁,hW⟩ := flight_writer_stock lines hτ A I hI a F basis hx hD hd Q hl E
    θ β W R₁ write h₁ hw hwE dw
  obtain ⟨D₂,hD₂,hL⟩ := flight_reader_stock lines hτ A I hI a F basis hx hD hd Q hl E
    hN hC β T L q mask R₂ read h₂ hr hq hrE dr
  obtain ⟨⟨V₁,hV₁,hWriter⟩,hStart⟩ := flight_writer_columns hΦ lines hτ A I hI a F basis hx
    hD hd Q hl E hM₀ hb hD₁ hN hC' θ β W R₁ h₁ hwE dw pw hW G hG V hV
  let stop := fun l j i r => ((T l j).arms i r).stop
  obtain ⟨⟨V₂,hV₂,hPilot⟩,hMiddle⟩ := flight_pilot_product (lines D₀ hD₀ hd₀) hd₀ hτ A I hI
    a F basis hx design hh hN hC Q hl costs hK₀ hS T β U₀ hU hD' hShape hAxes hp hBank
    hTr he stop (fun l j i r => right_mem_Icc.mpr ((T l j).arms i r).forward.le) V₁ hV₁
  have hEnd := (flight_reader_columns hΦ lines hτ A I hI a F basis hx hD hd Q hl E hM₀ hb hD₂
    hN hC' β T L q mask R₂ h₂ hq hrE dr pr hL H hH V₂ hV₂).2
  let δ := ε/3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let path := (List.finRange 6).reverse
  have hLen : path.length ≤ 6 := by simp [path]
  filter_upwards [hStart δ hδ,hMiddle δ hδ,hEnd δ hδ] with l h₀ h₁ h₂ i W₀ T₀ O z r m E₀ Z
    s hs t ht X Y₀ actual
  obtain ⟨φ,hφ,hAll⟩ := flight_trial_column Q (hl l i) z T₀ r (fun j => he l i j r) Z
    X (G l i s) Y₀ (H l i t) V (ε := δ) (by
      intro v hv
      have hv₁ := (hWriter l i s hs v hv).1
      have hv₂ := hPilot l i r path hLen _ hv₁
      exact ⟨(h₀ i v hv s hs).1,h₁ i r (hq l i) path hLen _ hv₁,(h₂ i _ hv₂ t ht).1⟩)
  exact ⟨φ,hφ,fun v hv => (hAll v hv).trans_eq (by dsimp only [δ]; ring)⟩

end QG.Scalar.Fields
