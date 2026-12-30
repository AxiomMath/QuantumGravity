import QG.Scalar.Fields.Flight.Instruments.FlightSwitchRun

/-! The stopped physical writer, uniformly in time and all settings
at a fixed array size. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt envelope)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- The only trajectory columns tested for compactness are ordinary.
The common time rescaling removes the writer width from the estimate. -/
theorem flight_writer_prefix
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (E : ℝ)
    {M₀ : ℝ} (hM₀ : 0 < M₀) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} {k : Scale N} {U : Slots P k} {C₀ : ℝ}
      {C₅ : Encoder} {M : Code k C₅}
      (θ β : ∀ l, α l → P.box)
      (W : ∀ l i, Writer w S P U M (θ l i) l C₀)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (W l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((W l i).lab.split.left.pull X)) →
      (∀ l i, (W l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i, StationPulseBounds (W l i).h (W l i).σ M₀) →
      ∀ V Z : Set Y.E, IsCompact V → IsCompact Z →
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
          let L := W l i
          let X := flightWriterRef a F basis hx L (β l i) (hl l i) (R l i)
          let Y₀ := flightDataRun w (P.z (β l i).val) L.lab (R l i) l 0 L.U
          ∀ G : ℝ → Unitary Y Y, StationSolution (fun s => ∑ j, (R l i).left.pull
            (stationWriterCommand a F basis hx L (β l i) (hl l i) j s)) 0 G →
          ∀ v : Y.E,
            (∀ s ∈ Ioo 0 (3*L.σ), L.h (s-2*L.σ) ≠ 0 →
              G s v ∈ V ∧ ∀ j, X j s (G s v) ∈ Z) →
            ∀ s ∈ Icc 0 (3*L.σ), ‖Y₀ s v - G s v‖ ≤ ε := by
  intro P N k U C₀ C₅ M θ β W J R hQ hE hRaw hp V Z hV hZ ε hε
  let bound := (k.s:ℝ) * M₀ * 3
  have hs : (0:ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hBound : 0 < bound := by dsimp only [bound]; positivity
  let δ := ε / bound
  have hδ : 0 < δ := div_pos hε hBound
  let γ := fun l => α l × ↥(Icc 0 P.time)
  have hAll := eventually_all.mpr fun j : Fin k.s =>
    flight_writer_cut lines hτ A I hI a F basis hx hD hd Q
      (α := γ) (fun l i => hl l i.1) E j (fun l i => θ l i.1) (fun l i => β l i.1)
      (fun _ i => i.2.val) (fun l i => W l i.1) (J := fun l i => J l i.1)
      (fun l i => R l i.1) (fun l i => hQ l i.1) (fun _ i => i.2.property)
      (fun l i => hE l i.1) (fun l i => hRaw l i.1) V Z hV hZ δ hδ
  filter_upwards [hAll] with l hAllRows i L X Y₀ G hG v hPath s ht
  have hCost : (k.s:ℝ) * (M₀ * δ) * 3 = ε := by
    rw [show (k.s:ℝ) * (M₀ * δ) * 3 = bound * δ by dsimp [bound]; ring]
    exact mul_div_cancel₀ ε hBound.ne'
  refine le_trans (flight_writer_run a F basis hx L (β l i) (hl l i) (R l i) G hG
    (hp l i) hδ.le v ?_ s ht) hCost.le
  intro t hTime hActive j
  have hDate : t ∈ Icc 0 P.time := ⟨hTime.1.le, (hTime.2.trans L.length.2.2.2).le⟩
  obtain ⟨hv,hx'⟩ := hPath t hTime hActive
  exact (hAllRows j (i,⟨t,hDate⟩) (G t v) hv).1 (hx' j)

end QG.Scalar.Fields
