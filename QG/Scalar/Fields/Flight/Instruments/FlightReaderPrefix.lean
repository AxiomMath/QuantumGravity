import QG.Scalar.Fields.Flight.Instruments.FlightSwitchRun

/-! The complete authorized, record-dependent receiver, including
every masked early stop on the physical split. -/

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

/-- The estimate is uniform over the true marks, predicted settings
and masks. Only enabled rows with nonzero pulse are tested. -/
theorem flight_reader_prefix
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
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} (_ : 0 < N) {k : Scale N} {U : Slots P k} {C₀ : ℝ}, 0 < C₀ →
      ∀ (β : ∀ l, α l → P.box)
      (T : ∀ l, α l → PilotPlan w P N l C₀)
      (L : ∀ l i, Reader w S U (T l i))
      (q : ∀ l, α l → Record) (mask : ∀ l, α l → Mask)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (L l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((L l i).lab.split.left.pull X)) →
      (∀ l i, q l i ∈ (T l i).records) → (∀ l i, (L l i).approximationError ≤ E) →
      (∀ l i r j u, let f := dilate l⁻¹ ((L l i).sources (q l i) r j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i, StationPulseBounds (L l i).h (L l i).σ M₀) →
      ∀ V Z : Set Y.E, IsCompact V → IsCompact Z →
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
          let O := L l i
          let a₀ := (T l i).finish
          let r := q l i
          let m := mask l i
          let X := flightReaderRef a F basis hx O (β l i) (hl l i) (R l i) r m
          let Y₀ := flightDataRun w (P.z (β l i).val) O.lab (R l i) l a₀ (O.U m r)
          ∀ G : ℝ → Unitary Y Y, StationSolution (fun s => ∑ j, (R l i).left.pull
            (∑ k, stationReaderCommand a F basis hx O (β l i) (hl l i) r m (j,k) s)) a₀ G →
          ∀ v : Y.E,
            (∀ s ∈ Ioo a₀ P.time, ∀ j, rowEnabled (T l i) O.date O.allow m r j →
              O.h (s-O.date r j) ≠ 0 → G s v ∈ V ∧ X j s (G s v) ∈ Z) →
            ∀ s ∈ Icc a₀ P.time, ‖Y₀ s v - G s v‖ ≤ ε := by
  intro P N hN k U C₀ hC β T L q mask J R hQ hq hE hRaw hp V Z hV hZ ε hε
  let ι := Canonical.StationRows.Group k U.layout.rows
  let width := b * k.s / (C₀ * (N:ℝ)^3) / 2
  have hs : (0:ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hWidth : 0 < width := by dsimp only [width]; positivity
  let B₀ := M₀ / width
  have hB : 0 < B₀ := div_pos hM₀ hWidth
  let bound := (Fintype.card ι:ℝ) * B₀ * P.time
  have hTime := P.future.1
  have hBound : 0 ≤ bound := by dsimp only [bound]; positivity
  let δ := ε / (1 + bound)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let γ := fun l => α l × ↥(Icc 0 P.time)
  have hAll := eventually_all.mpr fun j : ι =>
    flight_reader_cut lines hτ A I hI a F basis hx hD hd Q
      (α := γ) (fun l i => hl l i.1) E j (fun l i => β l i.1)
      (fun _ i => i.2.val) (fun l i => T l i.1) (fun l i => L l i.1)
      (fun l i => q l i.1) (fun l i => mask l i.1) (J := fun l i => J l i.1)
      (fun l i => R l i.1) (fun l i => hQ l i.1) (fun _ i => i.2.property)
      (fun l i => hq l i.1) (fun l i => hE l i.1) (fun l i => hRaw l i.1 j)
      V Z hV hZ δ hδ
  filter_upwards [hAll] with l hAllRows i O a₀ r m X Y₀ G hG v hPath s ht
  have hw : width ≤ O.σ := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [mul_comm O.σ]; exact O.place.1)
  have hPulse (t : ℝ) : |O.h t| ≤ B₀ :=
    ((hp l i).1 t).trans (div_le_div_of_nonneg_left hM₀.le hWidth hw)
  have hCost : (Fintype.card ι:ℝ) * (B₀ * δ) * P.time ≤ ε := by
    calc
      _ = bound * δ := by dsimp only [bound]; ring
      _ ≤ (1 + bound) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine le_trans (flight_reader_run a F basis hx O (β l i) (hl l i) (R l i) r (hq l i)
    m G hG hPulse hδ.le v ?_ s ht) hCost
  intro t hDate j hEnable hActive
  have ha : 0 ≤ a₀ := ((T l i).limits.1.trans ((T l i).limits.2.2 0 r).1).trans
    (((T l i).arms 0 r).forward.le.trans ((T l i).limits.2.2 0 r).2.1)
  have ht' : t ∈ Icc 0 P.time := ⟨ha.trans hDate.1.le,hDate.2.le⟩
  obtain ⟨hv,hx'⟩ := hPath t hDate j hEnable hActive
  exact (hAllRows j (i,⟨t,ht'⟩) (G t v) hv).1 hx'

end QG.Scalar.Fields
