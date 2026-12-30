import QG.Scalar.Fields.Flight.Instruments.FlightDataEnclosure
import QG.Scalar.Fields.Flight.Instruments.FlightDataMatch
import QG.Scalar.Fields.Flight.Instruments.FlightReaderPrefix
import QG.Scalar.Fields.Flight.Instruments.FlightReaderWork

/-! Uniform forward and inverse comparisons for the masked reader,
including the two cut powers and pulse drift at every stop. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- Compactly enclose the ordinary reader columns, then test the same
authorized record, mask and physical cut at every stop. -/
theorem flight_reader_columns {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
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
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b)
    {D₀ : Set (Op Y)} (hc : FlightCompactOperators D₀) :
    let P := B.prior hτ A I hI
    ∀ {N : ℕ} (_ : 0 < N) {k : Scale N} {U : Slots P k} {C₀ : ℝ} (_ : 0 < C₀)
      (β : ∀ l, α l → P.box)
      (T : ∀ l, α l → PilotPlan w P N l C₀)
      (L : ∀ l i, Reader w S U (T l i))
      (q : ∀ l, α l → Record) (mask : ∀ l, α l → Mask)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (L l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((L l i).lab.split.left.pull X)) →
      (∀ l i, q l i ∈ (T l i).records) → (∀ l i, (L l i).approximationError ≤ E) →
      (∀ l i r j u, let f := dilate l⁻¹ ((L l i).sources (q l i) r j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i, StationPulseBounds (L l i).h (L l i).σ M₀) →
      let Z := fun l i => flightReaderRef a F basis hx (L l i) (β l i) (hl l i) (R l i)
        (q l i) (mask l i)
      (∀ l i j, ∀ s ∈ Icc 0 P.time, Z l i j s ∈ D₀) →
      ∀ G : ∀ l, α l → ℝ → Unitary Y Y,
      (∀ l i, StationSolution (fun s => ∑ j, (R l i).left.pull
        (∑ k, stationReaderCommand a F basis hx (L l i) (β l i) (hl l i)
          (q l i) (mask l i) (j,k) s)) (T l i).finish (G l i)) →
      ∀ V : Set Y.E, IsCompact V →
        (∃ Z₀ : Set Y.E, IsCompact Z₀ ∧ ∀ l i, ∀ s ∈ Icc (T l i).finish P.time, ∀ v ∈ V,
          G l i s v ∈ Z₀ ∧ (G l i s).symm v ∈ Z₀) ∧
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ v ∈ V,
          let O := L l i
          let z := P.z (β l i).val
          let a₀ := (T l i).finish
          let r := q l i
          let m := mask l i
          let F₀ := flightDataRun w z O.lab (R l i) l a₀ (O.U m r)
          let X := fun j s => flightDrivenCut w (lab := O.lab) (R l i) z
            (O.programV m r j) l a₀ s
          FlightDataMatch O.h (O.date r) (rowEnabled (T l i) O.date O.allow m r)
            a₀ P.time F₀ (G l i) X (Z l i) v ε := by
  intro P N hN k U C₀ hC β T L q mask J R hQ hq hE hRaw hp Z hRef G hG V hV
  let ι := Canonical.StationRows.Group k U.layout.rows
  let width := b * k.s / (C₀ * (N:ℝ)^3) / 2
  have hs : (0:ℝ) < k.s := Nat.cast_pos.mpr k.usable.1
  have hWidth : 0 < width := by dsimp only [width]; positivity
  let B₀ := M₀ / width
  have hB₀ : 0 < B₀ := div_pos hM₀ hWidth
  have hσ (l : ℝ) (i : α l) : width ≤ (L l i).σ :=
    (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by rw [mul_comm (L l i).σ]; exact (L l i).place.1)
  have hFinish (l : ℝ) (i : α l) : 0 ≤ (T l i).finish :=
    ((T l i).limits.1.trans ((T l i).limits.2.2 0 (q l i)).1).trans
      (((T l i).arms 0 (q l i)).forward.le.trans ((T l i).limits.2.2 0 (q l i)).2.1)
  have hDate (l : ℝ) (i : α l) (s : ℝ) (hs : s ∈ Icc (T l i).finish P.time) :
      s ∈ Icc 0 P.time := ⟨(hFinish l i).trans hs.1, hs.2⟩
  obtain ⟨W, hW, hEnclose⟩ := flight_data_enclosure hc ι (B₀ * P.time) hV
  let good (l : ℝ) (i : α l) (v : Y.E) := ∀ s ∈ Icc (T l i).finish P.time,
    G l i s v ∈ W ∧ ∀ A ∈ D₀, A (G l i s v) ∈ W ∧ (A^2) (G l i s v) ∈ W
  have hGood (l : ℝ) (i : α l) (v : Y.E) (hv : v ∈ V) :
      good l i v ∧ ∀ t ∈ Icc (T l i).finish P.time, good l i ((G l i t).symm v) ∧
        ∀ A ∈ D₀, good l i (pullOp (G l i t) A v) ∧ good l i (pullOp (G l i t) (A^2) v) := by
    let O := L l i
    let r := q l i
    let m := mask l i
    let ret := fun j s => (stationDateReturn a F basis hx O.lab S (P.z (β l i).val)
      (hl l i) (O.date r j) (O.frame r j) (U.layout.group j) s).identify
    have hSol : StationSolution (fun s => ∑ j : ι, (R l i).left.pull
        (stationReaderCommand a F basis hx O (β l i) (hl l i) r m j s)) (T l i).finish (G l i) := by
      simpa only [ι, Canonical.StationRows.Group, Fintype.sum_prod_type, map_sum] using hG l i
    refine hEnclose O.lab (R l i) l (T l i).finish P.time O.h (O.date r)
      (O.programV m r) ret (rowEnabled (T l i) O.date O.allow m r) (G l i) hSol ?_ v hv
    intro j _ s hs _
    refine ⟨?_, hRef l i j s (hDate l i s hs)⟩
    have hPulse : |O.h (s - O.date r j)| ≤ B₀ :=
      ((hp l i).1 _).trans (div_le_div_of_nonneg_left hM₀.le hWidth (hσ l i))
    calc
      _ ≤ (P.time - (T l i).finish) * B₀ :=
        mul_le_mul_of_nonneg_left hPulse (sub_nonneg.mpr (hs.1.trans hs.2))
      _ ≤ P.time * B₀ := mul_le_mul_of_nonneg_right (sub_le_self _ (hFinish l i)) hB₀.le
      _ = B₀ * P.time := mul_comm _ _
  refine ⟨⟨W, hW, ?_⟩, ?_⟩
  · intro l i s hs v hv
    have h := hGood l i v hv
    refine ⟨(h.1 s hs).1, ?_⟩
    have hStart : (T l i).finish ∈ Icc (T l i).finish P.time := ⟨le_rfl, hs.1.trans hs.2⟩
    have hBack := ((h.2 s hs).1 _ hStart).1
    rwa [(hG l i).1] at hBack
  intro ε hε
  let M := 6 * (Fintype.card ι:ℝ) * B₀
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hDen : 0 < 3 + M := by positivity
  let δ := ε / (3 + M)
  have hδ : 0 < δ := div_pos hε hDen
  have hBudget (r : ℝ) (hr : r ≤ 3 + M) : r * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right hr hδ.le).trans_eq (mul_div_cancel₀ ε hDen.ne')
  have hPrefix := flight_reader_prefix lines hτ A I hI a F basis hx hD hd Q hl E hM₀ hb
    hN hC β T L q mask R hQ hq hE hRaw hp W W hW hW δ hδ
  let γ := fun l => α l × ↥(Icc 0 P.time)
  have hCuts := eventually_all.mpr fun j : ι =>
    flight_reader_cut lines hτ A I hI a F basis hx hD hd Q
      (α := γ) (fun l i => hl l i.1) E j (fun l i => β l i.1)
      (fun _ i => i.2.val) (fun l i => T l i.1) (fun l i => L l i.1)
      (fun l i => q l i.1) (fun l i => mask l i.1) (J := fun l i => J l i.1)
      (fun l i => R l i.1) (fun l i => hQ l i.1) (fun _ i => i.2.property)
      (fun l i => hq l i.1) (fun l i => hE l i.1) (fun l i => hRaw l i.1 j)
      W W hW hW δ hδ
  filter_upwards [hPrefix, hCuts] with l hPrefixAt hCutsAt i v hv O z a₀ r m F₀ X
  refine flight_data_match (D := D₀) (W := W) (M := M) F₀ (G l i) X (Z l i) v hδ.le
    (hBudget _ (le_add_of_nonneg_right hM))
    (hBudget _ (le_add_of_nonneg_left (by norm_num))) ?_ ?_ (hGood l i v hv) ?_
  · intro j _ s hs _
    have hDate' := hDate l i s hs
    refine ⟨hRef l i j s hDate', ?_, fun u hu => hCutsAt j (i, ⟨s, hDate'⟩) u hu⟩
    have hProgram : ‖O.programV m r j‖ ≤ 1 := by
      rw [(O.retune m r j).cutLaw]
      exact (stationPullNorm _ _).trans (O.setup r (hq l i) j).2.2.2.2.1
    unfold X flightDrivenCut
    exact (pullNorm _ _).trans ((stationPullNorm _ _).trans ((stationPullNorm _ _).trans hProgram))
  · intro d hd hStop
    refine (flight_reader_work a F basis hx hΦ O (β l i) (hl l i) (R l i) r (hq l i)
      m (G l i) (hG l i) (hp l i) hδ.le v d hd hStop).trans ?_
    have hRate : M₀ / O.σ ≤ B₀ := div_le_div_of_nonneg_left hM₀.le hWidth (hσ l i)
    calc
      _ = (Fintype.card ι:ℝ) * (6 * δ) * (M₀ / O.σ) := by ring
      _ ≤ (Fintype.card ι:ℝ) * (6 * δ) * B₀ := mul_le_mul_of_nonneg_left hRate (by positivity)
      _ = M * δ := by dsimp only [M]; ring
  · intro u hu s hs
    refine hPrefixAt i (G l i) (hG l i) u ?_ s hs
    intro t ht j _ _
    have ht' : t ∈ Icc (T l i).finish P.time := ⟨ht.1.le, ht.2.le⟩
    have h := hu t ht'
    exact ⟨h.1, (h.2 _ (hRef l i j t (hDate l i t ht'))).1⟩

end QG.Scalar.Fields
