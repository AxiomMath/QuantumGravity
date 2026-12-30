import QG.Scalar.Fields.Flight.Instruments.FlightWriterCut

/-! Masked receiver insertions on the true flight, with the programmed
prediction, date and battery offset. -/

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

/-- One threshold covers all admissible records and masks for this
row. The estimate retains the actual retuned cut and its square. -/
theorem flight_reader_cut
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
      (r : Canonical.StationRows.Group k U.layout.rows)
      (β : ∀ l, α l → P.box) (s : ∀ l, α l → ℝ)
      (T : ∀ l, α l → PilotPlan w P N l C₀)
      (L : ∀ l i, Reader w S U (T l i))
      (q : ∀ l, α l → Record) (mask : ∀ l, α l → Mask)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (L l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((L l i).lab.split.left.pull X)) →
      (∀ l i, s l i ∈ Icc 0 P.time) → (∀ l i, q l i ∈ (T l i).records) →
      (∀ l i, (L l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((L l i).sources (q l i) r j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      ∀ V Z : Set Y.E, IsCompact V → IsCompact Z →
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ v ∈ V,
          let W := L l i
          let z := P.z (β l i).val
          let R₀ := stationDateReturn a F basis hx W.lab S z (hl l i) (W.date (q l i) r)
            (W.frame (q l i) r) (U.layout.group r) (s l i)
          let O := W.programV (mask l i) (q l i) r
          let X := stationWaitedCut (R l i) R₀ O l (T l i).finish (s l i)
          let Y₀ := flightDrivenCut w (lab := W.lab) (R l i) z O l (T l i).finish (s l i)
          (X v ∈ Z → ‖Y₀ v - X v‖ ≤ ε) ∧
          ((X^2) v ∈ Z → ‖(Y₀^2) v - (X^2) v‖ ≤ ε) := by
  intro P N k U C₀ r β s T L q mask J R hQ hs hq hE hRaw V Z hV hZ ε hε
  obtain ⟨D',hD',hd',hLabels⟩ :=
    flight_corrected_labels (ι := ↥(U.layout.group r)) E hD hd
  have hr (l : ℝ) (i : α l) : ∃ v : (L l i).lab.equipment.E, ‖v‖ = 1 := by
    obtain ⟨v,hv,_⟩ := (L l i).initial
    exact ⟨(L l i).ports.V 0 v, (((L l i).ports.V 0).norm_map v).trans hv⟩
  have ht (l : ℝ) (i : α l) : s l i ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr hτ.le).trans (hs l i).1, (hs l i).2.trans (half_le_self hτ.le)⟩
  let R₀ := fun l i => stationDateReturn a F basis hx (L l i).lab S (P.z (β l i).val)
    (hl l i) ((L l i).date (q l i) r) ((L l i).frame (q l i) r) (U.layout.group r) (s l i)
  have h := flight_applied_cut (lines D' hD' hd') hd' Q hl β s
    (fun l i => (L l i).date (q l i) r) ht (fun l i => (L l i).lab)
    (fun l i => (L l i).frame (q l i) r) (U.layout.group r) R hQ hr
    (fun l i => hLabels (hl l i) (hE l i) ((L l i).setup _ (hq l i) r).2.2.1
      (fun j => hRaw l i j.1 j.2)) R₀ V Z hV hZ ε hε
  filter_upwards [h] with l hAll i
  have hn : ‖(L l i).programV (mask l i) (q l i) r‖ ≤ 1 := by
    rw [((L l i).retune (mask l i) (q l i) r).cutLaw]
    exact (stationPullNorm _ _).trans ((L l i).setup _ (hq l i) r).2.2.2.2.1
  exact hAll i _ (stationReaderOn (L l i) (q l i) (hq l i) r (R₀ l i) (mask l i))
    hn (T l i).finish

end QG.Scalar.Fields
