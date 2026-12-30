import QG.Scalar.Fields.Flight.Instruments.FlightDataEnclosure
import QG.Scalar.Fields.Flight.Instruments.FlightDataMatch
import QG.Scalar.Fields.Flight.Instruments.FlightWriterPrefix
import QG.Scalar.Fields.Flight.Instruments.FlightWriterWork

/-! Compact ordinary writer columns and uniform comparison at every stop. -/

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

theorem flight_writer_columns {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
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
      {C₅ : Encoder} {M : Code k C₅}
      (θ β : ∀ l, α l → P.box)
      (W : ∀ l i, Writer w S P U M (θ l i) l C₀)
      {J : ∀ l, α l → Hilbert} (R : ∀ l i, Split (W l i).lab.H (J l i) Y),
      (∀ l i X, Q.left.pull X = (R l i).left.pull ((W l i).lab.split.left.pull X)) →
      (∀ l i, (W l i).approximationError ≤ E) →
      (∀ l i j u, let f := dilate l⁻¹ ((W l i).sources j u).axis
        f ∈ D ∧ FlightZeroMean f) →
      (∀ l i, StationPulseBounds (W l i).h (W l i).σ M₀) →
      let Z := fun l i => flightWriterRef a F basis hx (W l i) (β l i) (hl l i) (R l i)
      (∀ l i j, ∀ s ∈ Icc 0 P.time, Z l i j s ∈ D₀) →
      ∀ G : ∀ l, α l → ℝ → Unitary Y Y,
      (∀ l i, StationSolution (fun s => ∑ j, (R l i).left.pull
        (stationWriterCommand a F basis hx (W l i) (β l i) (hl l i) j s)) 0 (G l i)) →
      ∀ V : Set Y.E, IsCompact V →
        (∃ Z₀ : Set Y.E, IsCompact Z₀ ∧ ∀ l i, ∀ s ∈ Icc 0 (3*(W l i).σ), ∀ v ∈ V,
          G l i s v ∈ Z₀ ∧ (G l i s).symm v ∈ Z₀) ∧
        ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ∀ v ∈ V,
          let L := W l i
          let z := P.z (β l i).val
          let F₀ := flightDataRun w z L.lab (R l i) l 0 L.U
          let X := fun j s => flightDrivenCut w (lab := L.lab) (R l i) z (L.V j) l 0 s
          FlightDataMatch L.h (fun _ => 2*L.σ) (fun _ => True) 0 (3*L.σ)
            F₀ (G l i) X (Z l i) v ε := by
  intro P N hN k U C₀ hC₀ C₅ M θ β W J R hQ hE hRaw hp Z hZ G hG V hV
  have hσ (l : ℝ) (i : α l) : 0 < (W l i).σ := (W l i).length.2.2.1.1
  have hDate (l : ℝ) (i : α l) (s : ℝ) (hs : s ∈ Icc 0 (3*(W l i).σ)) :
      s ∈ Icc 0 P.time := ⟨hs.1, hs.2.trans (W l i).length.2.2.2.le⟩
  let D (l : ℝ) (i : α l) (j : Fin k.s) (s : ℝ) :=
    (stationDateReturn a F basis hx (W l i).lab S (P.z (β l i).val) (hl l i)
      (2*(W l i).σ) (W l i).T (groupAt k j none) s).identify
  obtain ⟨C₁, hC₁, hEnclose⟩ := flight_data_enclosure hc (Fin k.s) (3*M₀) hV
  let good (l : ℝ) (i : α l) (u : Y.E) :=
    ∀ s ∈ Icc 0 (3*(W l i).σ), G l i s u ∈ C₁ ∧
      ∀ A ∈ D₀, A (G l i s u) ∈ C₁ ∧ (A^2) (G l i s u) ∈ C₁
  have hGood (l : ℝ) (i : α l) (v : Y.E) (hv : v ∈ V) :
      good l i v ∧ ∀ s ∈ Icc 0 (3*(W l i).σ), good l i ((G l i s).symm v) ∧
        ∀ A ∈ D₀, good l i (pullOp (G l i s) A v) ∧ good l i (pullOp (G l i s) (A^2) v) := by
    refine hEnclose (W l i).lab (R l i) l 0 (3*(W l i).σ) (W l i).h
      (fun _ => 2*(W l i).σ) (W l i).V (D l i) (fun _ => True) (G l i)
      (hG l i) ?_ v hv
    intro j _ s hs _
    refine ⟨?_, hZ l i j s (hDate l i s hs)⟩
    rw [sub_zero]
    have hPos := hσ l i
    calc
      _ ≤ (3*(W l i).σ) * (M₀/(W l i).σ) :=
        mul_le_mul_of_nonneg_left ((hp l i).1 _) (by positivity)
      _ = 3*M₀ := by field_simp
  refine ⟨⟨C₁, hC₁, ?_⟩, ?_⟩
  · intro l i s hs v hv
    obtain ⟨hFor, hRev⟩ := hGood l i v hv
    have hZero : (0 : ℝ) ∈ Icc 0 (3*(W l i).σ) := ⟨le_rfl, hs.1.trans hs.2⟩
    have hBack := ((hRev s hs).1 0 hZero).1
    rw [(hG l i).1] at hBack
    exact ⟨(hFor s hs).1, hBack⟩
  intro ε hε
  have hs : 0 < (k.s : ℝ) := Nat.cast_pos.mpr k.usable.1
  have hm : 0 < (k.m : ℝ) := by
    have hslots := k.usable.1
    have hr := k.usable.2.2.1
    have hcols := k.usable.2.2.2
    unfold Scale.m
    positivity
  let width : ℝ := k.s*b/((N:ℝ)*k.m)/C₀/2
  have hWidth : 0 < width := by dsimp only [width]; positivity
  have hWidthLe (l : ℝ) (i : α l) : width ≤ (W l i).σ :=
    (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by simpa only [mul_comm (W l i).σ 2] using (W l i).length.1)
  let rate : ℝ := 6*(k.s:ℝ)*(M₀/width)
  let cost := max 3 rate
  have hCost : 0 < cost := (by norm_num : (0:ℝ) < 3).trans_le (le_max_left _ _)
  let δ := ε / cost
  have hδ : 0 < δ := div_pos hε hCost
  have hPay : cost * δ = ε := mul_div_cancel₀ ε hCost.ne'
  have hSmall : 3*δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_max_left (3:ℝ) rate) hδ.le).trans_eq hPay
  have hDrift : rate*δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_max_right (3:ℝ) rate) hδ.le).trans_eq hPay
  have hPrefix := flight_writer_prefix lines hτ A I hI a F basis hx hD hd Q hl E hM₀
    θ β W R hQ hE hRaw hp C₁ C₁ hC₁ hC₁ δ hδ
  let γ := fun l => α l × ↥(Icc 0 P.time)
  have hCuts := eventually_all.mpr fun j : Fin k.s =>
    flight_writer_cut lines hτ A I hI a F basis hx hD hd Q
      (α := γ) (fun l i => hl l i.1) E j (fun l i => θ l i.1) (fun l i => β l i.1)
      (fun _ i => i.2.val) (fun l i => W l i.1) (J := fun l i => J l i.1)
      (fun l i => R l i.1) (fun l i => hQ l i.1) (fun _ i => i.2.property)
      (fun l i => hE l i.1) (fun l i => hRaw l i.1) C₁ C₁ hC₁ hC₁ δ hδ
  filter_upwards [hPrefix, hCuts] with l hPrefixAt hCutsAt
  intro i v hv L z F₀ X
  have hApprox (u : Y.E) (hu : good l i u) :
      ∀ s ∈ Icc 0 (3*L.σ), ‖F₀ s u - G l i s u‖ ≤ δ := by
    apply hPrefixAt i (G l i) (hG l i) u
    intro s hs _
    have hs' : s ∈ Icc 0 (3*L.σ) := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨hMem, hImages⟩ := hu s hs'
    exact ⟨hMem, fun j => (hImages _ (hZ l i j s (hDate l i s hs'))).1⟩
  have hDriftCost : (k.s:ℝ) * (2 * (M₀/L.σ) * (3*δ)) ≤ rate*δ := by
    have hRatio : M₀/L.σ ≤ M₀/width := div_le_div_of_nonneg_left hM₀.le hWidth (hWidthLe l i)
    calc
      _ = (6*(k.s:ℝ)*(M₀/L.σ))*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRatio (by positivity)) hδ.le
  refine flight_data_match (D := D₀) (W := C₁) (M := rate) F₀ (G l i) X (Z l i)
    v hδ.le hSmall hDrift ?_ ?_ (hGood l i v hv) hApprox
  · intro j _ s hs _
    have hTime := hDate l i s hs
    refine ⟨hZ l i j s hTime, ?_, fun u hu => hCutsAt j (i,⟨s,hTime⟩) u hu⟩
    let E₀ := stationPrefixIdleLift L.lab.split ((entrance w z l).trans (x.wait (l*s)))
    change ‖(R l i).left.pull (pullOp (stationCopyBattery L.lab l 0 s) (pullOp E₀ (L.V j)))‖ ≤ 1
    exact (pullNorm (R l i).left.toOperation _).trans
      ((stationPullNorm _ _).trans ((stationPullNorm _ _).trans (L.cuts j).2.1))
  · intro d hd hDiff
    exact (flight_writer_work a F basis hx hΦ L (β l i) (hl l i) (R l i) (G l i)
      (hG l i) (hp l i) hδ.le v d hd (fun j => hDiff j trivial)).trans hDriftCost

end QG.Scalar.Fields
