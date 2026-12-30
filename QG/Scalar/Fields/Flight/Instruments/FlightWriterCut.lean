import QG.Scalar.Fields.Flight.Instruments.FlightAppliedCut
import QG.Scalar.Fields.Flight.Instruments.FlightLabels
import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand
import QG.Scalar.Measurements.Stations.Optics.SeedPrior

/-! The installed writer pulse, from compact raw comoving sources. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- The physical insertion in the entrance interaction picture,
with the laboratory clock running from a. -/
def flightDrivenCut (w : Field x) {lab : Apparatus x} {J Y : Hilbert}
    (P : Split lab.H J Y) (z : Label) (O : Op lab.H) (l a s : ℝ) : Op Y :=
  let U := stationPrefixIdleLift lab.split ((entrance w z l).trans (x.wait (l*s)))
  P.left.pull (pullOp (stationCopyBattery lab l a s) (pullOp U O))

/-- The estimate is uniform at true dates for every writer setting
with the tested compact sources and correction tolerance at most E. -/
theorem flight_writer_cut
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {C : ℝ} {H : Harmonics}
    (A : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary F basis)
    {D : Set Amp} (hD : IsCompact (ampLp '' D)) (hd : ∀ f ∈ D, Amplitude f)
    {K Y : Hilbert} (Q : Split x.H K Y)
    {α : ℝ → Type*} (hl : ∀ l, α l → 0 < l) (E : ℝ) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} {k : Scale N} {U : Slots P k} {C₀ : ℝ}
      {C₅ : Encoder} {M : Code k C₅} (r : Fin k.s)
      (θ β : ∀ l, α l → P.box) (s : ∀ l, α l → ℝ)
      (W : ∀ l i, Writer w S P U M (θ l i) l C₀)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (W l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((W l i).lab.split.left.pull X)) →
      (∀ l i, s l i ∈ Icc 0 P.time) → (∀ l i, (W l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      ∀ V Z : Set Y.E, IsCompact V → IsCompact Z →
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ v ∈ V,
          let L := W l i
          let z := P.z (β l i).val
          let R₀ := stationDateReturn a F basis hx L.lab S z (hl l i) (2*L.σ)
            L.T (groupAt k r none) (s l i)
          let X := stationWaitedCut (R l i) R₀ (L.V r) l 0 (s l i)
          let Y₀ := flightDrivenCut w (lab := L.lab) (R l i) z (L.V r) l 0 (s l i)
          (X v ∈ Z → ‖Y₀ v - X v‖ ≤ ε) ∧
          ((X^2) v ∈ Z → ‖(Y₀^2) v - (X^2) v‖ ≤ ε) := by
  intro P N k U C₀ C₅ M r θ β s W J R hQ hs hE hRaw V Z hV hZ ε hε
  obtain ⟨D',hD',hd',hLabels⟩ := flight_writer_labels U.layout E hD hd
  have hr (l : ℝ) (i : α l) : ∃ v : (W l i).lab.equipment.E, ‖v‖ = 1 := by
    obtain ⟨v,hv,_⟩ := (W l i).fresh.2
    exact ⟨(W l i).R.V 0 v, (((W l i).R.V 0).norm_map v).trans hv⟩
  have ht (l : ℝ) (i : α l) : s l i ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans (hs l i).1, (hs l i).2.trans (half_le_self hτ.le)⟩
  let R₀ := fun l i => stationDateReturn a F basis hx (W l i).lab S (P.z (β l i).val)
    (hl l i) (2*(W l i).σ) (W l i).T (groupAt k r none) (s l i)
  have h := flight_applied_cut (lines D' hD' hd') hd' Q hl β s (fun l i => 2*(W l i).σ)
    ht (fun l i => (W l i).lab) (fun l i => (W l i).T) (groupAt k r none) R hQ hr
    (fun l i j => hLabels (hl l i) (hE l i) (fun j t => ((W l i).sources j t).axis)
      (W l i).installed (hRaw l i) (j.1.val,j.2)) R₀ V Z hV hZ ε hε
  filter_upwards [h] with l hAll i
  exact hAll i _ (stationWriterOn (W l i) r (R₀ l i)) ((W l i).cuts r).2.1 0

end QG.Scalar.Fields
