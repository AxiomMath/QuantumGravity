import QG.Scalar.Measurements.Stations.StationSeedCells

/-! A uniform finite affine grid and its actual nominal ADM hit dates. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.StationPlacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Descending centres leave an entire gap between the closed cells.
The centre spacing and width coefficients are fixed before the scale
and number of registered rows. -/
theorem stationAffineGrid_centered (I : Band) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ d₀ > (0 : ℝ), ∃ a₀ ∈ Ioo 0 d₀,
      ∀ {N m : ℕ}, 0 < N → (m:ℝ) ≤ M*N →
      ∃ cell : Fin m → Cell,
        (∀ i, (cell i).lower + (cell i).upper = 2 * (cell i).center) ∧
        (∀ i, (cell i).range ⊆ I.range) ∧
        (∀ i j, i < j → (cell j).upper < (cell i).lower) ∧
        (∀ i, (cell i).upper - (cell i).lower = a₀*(b/N)) ∧
        (∀ i, (cell i).center = I.center - (i.val:ℝ)*(d₀*(b/N))) ∧
        (∀ i j, (cell i).center - (cell j).center = ((j.val:ℝ)-(i.val:ℝ))*(d₀*(b/N))) ∧
        (∀ i j, i < j → d₀*(b/N) ≤ (cell i).center - (cell j).center) := by
  let d₀ := I.width/((M+1)*b)
  let a₀ := d₀/2
  have hM₁ : 0 < M+1 := by linarith
  have hd₀ : 0 < d₀ := div_pos I.inside.1 (mul_pos hM₁ hb)
  have ha₀ : 0 < a₀ := half_pos hd₀
  refine ⟨d₀,hd₀,a₀,⟨ha₀,half_lt_self hd₀⟩,?_⟩
  intro N m hN hm
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let Δ := d₀*(b/N)
  let w := a₀*(b/N)
  have hΔ : 0 < Δ := mul_pos hd₀ (div_pos hb hN₀)
  have hw : w = Δ/2 := by dsimp [w,a₀,Δ]; ring
  have hw₀ : 0 < w := hw ▸ half_pos hΔ
  have hnΔ : (N:ℝ)*Δ = I.width/(M+1) := by
    dsimp [Δ,d₀]
    field_simp
  have hGrid : (m:ℝ)*Δ < I.width := by
    calc
      _ ≤ (M*(N:ℝ))*Δ := mul_le_mul_of_nonneg_right hm hΔ.le
      _ = M*(I.width/(M+1)) := by rw [mul_assoc, hnΔ]
      _ < I.width := by
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ hM₁).mpr
        linarith only [I.inside.1]
  let centre (i : Fin m) := I.center - (i.val:ℝ)*Δ
  let cell (i : Fin m) : Cell :=
    ⟨centre i - w/2, centre i, centre i+w/2, by constructor <;> linarith only [hw₀]⟩
  have hDiff (i j : Fin m) : (cell i).center - (cell j).center =
      ((j.val:ℝ)-(i.val:ℝ))*Δ := by
    dsimp only [cell,centre]
    ring
  have hGap (i j : Fin m) (hij : i < j) : Δ ≤ (cell i).center - (cell j).center := by
    have hj : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    rw [hDiff]
    have hStep : (1:ℝ) ≤ (j.val:ℝ)-(i.val:ℝ) := by linarith only [hj]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hStep hΔ.le
  refine ⟨cell,?_,?_,?_,?_,fun _ => rfl,hDiff,hGap⟩
  · intro i
    change centre i - w/2 + (centre i + w/2) = 2 * centre i
    ring
  · intro i u hu
    have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hUpper := mul_le_mul_of_nonneg_right hi hΔ.le
    have hi₀ : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have hNonneg : 0 ≤ (i.val:ℝ)*Δ := mul_nonneg hi₀ hΔ.le
    have hm₁ : (1:ℝ) ≤ m := by linarith only [hi,hi₀]
    have hmΔ : Δ ≤ (m:ℝ)*Δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm₁ hΔ.le
    change centre i - w/2 ≤ u ∧ u ≤ centre i+w/2 at hu
    change I.center - I.width < u ∧ u < I.center + I.width
    dsimp only [centre] at hu
    constructor <;> linarith only [hu.1,hu.2,hUpper,hNonneg,hGrid,hw,hmΔ,hΔ]
  · intro i j hij
    have hG := hGap i j hij
    change Δ ≤ centre i-centre j at hG
    change centre j + w/2 < centre i - w/2
    linarith only [hG,hw,hΔ]
  · intro i
    change centre i+w/2-(centre i-w/2) = w
    ring

/-- The width, order and centres of the affine grid. -/
theorem stationAffineGrid_exists (I : Band) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ d₀ > (0 : ℝ), ∃ a₀ ∈ Ioo 0 d₀,
      ∀ {N m : ℕ}, 0 < N → (m:ℝ) ≤ M*N →
      ∃ cell : Fin m → Cell,
        (∀ i, (cell i).range ⊆ I.range) ∧
        (∀ i j, i < j → (cell j).upper < (cell i).lower) ∧
        (∀ i, (cell i).upper - (cell i).lower = a₀*(b/N)) ∧
        (∀ i, (cell i).center = I.center - (i.val:ℝ)*(d₀*(b/N))) ∧
        (∀ i j, (cell i).center - (cell j).center = ((j.val:ℝ)-(i.val:ℝ))*(d₀*(b/N))) ∧
        (∀ i j, i < j → d₀*(b/N) ≤ (cell i).center - (cell j).center) := by
  obtain ⟨d,hd,a,ha,h⟩ := stationAffineGrid_centered I hb hM
  refine ⟨d,hd,a,ha,?_⟩
  intro N m hN hm
  obtain ⟨cell,_,rest⟩ := h hN hm
  exact ⟨cell,rest⟩

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C : ℝ} {center : Param} {H : Harmonics}

/-- Nominal dates for Slots are the actual hits at the prior centre and
are strictly increasing in the same order as the receiver rows. -/
theorem SeedBox.station_nominal_dates (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) {m : ℕ} (cell : Fin m → Cell)
    (hLayer : ∀ i, (cell i).range ⊆ I.range)
    (hOrder : ∀ i j, i < j → (cell j).upper ≤ (cell i).lower) :
    let P := B.prior hτ V I hI
    ∃ hit : Fin m → ℝ, ∃ t : Fin m → ℝ,
      (∀ i, StationReservedCentre (P.D P.center) (cell i) (hit i)) ∧
      (∀ i, t i = date (P.D P.center) (hit i)) ∧
      (∀ i, t i ∈ Ioo 0 P.time) ∧ StrictMono t := by
  intro P
  let D := P.D P.center
  have hCenter : center ∈ closedBall center B.r := mem_closedBall_self B.positive.1.le
  have hInside (i : Fin m) : (cell i).range ⊆ Ioo 0 D.B :=
    (hLayer i).trans (subset_closure.trans (P.interior P.center hCenter))
  choose hit hh using fun i => stationReserved_centre_exists D (cell i) (hInside i)
  refine ⟨hit,fun i => date D (hit i),hh,fun _ => rfl,?_,?_⟩
  · intro i
    have hActive := hLayer i (hh i).1.2
    have hDate := B.hit_date_bounds (B.covers hCenter)
      (Ioo_subset_Ioc_self (hh i).1.1) (hActive.2.le.trans hI)
    change date D (hit i) ∈ Ioo 0 (τ/2)
    exact ⟨(div_pos B.spans.1 (by norm_num)).trans hDate.1,
      hDate.2.trans (by linarith only [hTime])⟩
  · intro i j hij
    have hCentre : (cell j).center < (cell i).center :=
      ((cell j).ordered.2.trans_le (hOrder i j hij)).trans (cell i).ordered.1
    have hi := Ioo_subset_Icc_self (hh i).1.1
    have hj := Ioo_subset_Icc_self (hh j).1.1
    have hr : hit j < hit i := (D.affineClock.2.1.lt_iff_lt hj hi).mp (by
      rw [(hh i).2,(hh j).2]
      exact hCentre)
    obtain ⟨E,hSeed,hE,_⟩ := (B.tracks center (B.covers hCenter)).chart
    have hD : E.realize hχ hSeed = D := hE
    rw [← hD] at hi hj ⊢
    exact IncomingTube.date_strictAnti E (E.arc hj) (E.arc hi) hr

end QG.Scalar.Measurements.Stations
