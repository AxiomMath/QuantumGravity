import QG.Scalar.Measurements.Stations.Readout.StationSeedDates
import QG.Scalar.Measurements.Stations.Readout.StationReservedScale

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open Filter Set Metric

set_option autoImplicit false

/-- Every reserved reader date admits the same comparison interval.
The scale threshold is fixed before the reader and its registration. -/
theorem stationReaderWindow {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {p : Param} {b τ : ℝ}
    (B : SeedBox e hχ b τ p) (hτ : 0 < τ) (ht : 4*b < τ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ {C₀ : ℝ} {H : Harmonics} (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
        (I : Band) (hI : I.B ≤ 7*b/8),
      let P := B.prior hτ V I hI
      ∀ {w : Field x} {S : History → Tangent} {k : Scale N} {L : ℝ} {A : Slots P k}
        {T : PilotPlan w P N L C} (D : Reader w S A T) (r : Record), r ∈ T.records →
        let a := b/(N:ℝ)^2
        D.σ ≤ a ∧ ∀ i, ∀ s ∈ Icc (-a) a, D.date r i + s ∈ Ioo 0 P.time := by
  have hb : 0 < b := B.spans.1
  have hGap : 0 < τ/2 - 2*b := by linarith only [ht]
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNat.eventually_ge_atTop (48*C), hNat.eventually_ge_atTop (8*C^2),
    hNat.eventually_ge_atTop (b/(τ/2 - 2*b))] with N hNC hNCSq hNGap
  have hN48 : (48:ℝ) ≤ N := by linarith only [hC, hNC]
  have hN₂ : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith only [hN48])
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hN₂
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨hN, ?_⟩
  intro C₀ H V I hI P w S k L A T D r hr a
  have hNSq : (N:ℝ) ≤ (N:ℝ)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hN₀.le (by linarith only [hN48])
  have ha : a ≤ b/(N:ℝ) := div_le_div_of_nonneg_left hb.le hN₀ hNSq
  have haSmall : a ≤ b/48 :=
    ha.trans (div_le_div_of_nonneg_left hb.le (by norm_num) hN48)
  have haGap : a ≤ τ/2 - 2*b :=
    ha.trans ((div_le_iff₀ hN₀).2 (by simpa only [mul_comm] using (div_le_iff₀ hGap).1 hNGap))
  have hWidth : C*b/(N:ℝ) ≤ b/48 := by
    apply (div_le_iff₀ hN₀).2
    calc
      C*b ≤ ((N:ℝ)/48)*b := mul_le_mul_of_nonneg_right (by linarith only [hNC]) hb.le
      _ = (b/48)*(N:ℝ) := by ring
  have hBand := (div_le_iff₀ (sq_pos_of_pos hN₀)).1 (stationReserved_bandRatio k hN₂)
  rw [show 48/(N:ℝ)*(N:ℝ)^2 = 48*(N:ℝ) by field_simp] at hBand
  have hBandSq : (k.s:ℝ)^2 ≤ 8*(N:ℝ) := by linarith only [hBand]
  have hScale : C*(k.s:ℝ) ≤ N := by
    apply le_of_sq_le_sq _ hN₀.le
    calc
      (C*(k.s:ℝ))^2 = C^2*(k.s:ℝ)^2 := by ring
      _ ≤ C^2*(8*(N:ℝ)) := mul_le_mul_of_nonneg_left hBandSq (sq_nonneg C)
      _ = (8*C^2)*(N:ℝ) := by ring
      _ ≤ (N:ℝ)*N := mul_le_mul_of_nonneg_right hNCSq hN₀.le
      _ = (N:ℝ)^2 := (pow_two _).symm
  have hPulse : 2*D.σ ≤ a := D.place.2.1.trans (calc
    C*b*k.s/(N:ℝ)^3 = b*(C*k.s)/(N:ℝ)^3 := by ring
    _ ≤ b*(N:ℝ)/(N:ℝ)^3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hScale hb.le) (pow_nonneg hN₀.le _)
    _ = a := by dsimp only [a]; field_simp)
  refine ⟨by linarith only [hPulse, D.pulseLaw.1], ?_⟩
  intro i s hs
  have hWindow := ((D.place.2.2.2.2 r hr).1 i).2.2.1
  obtain ⟨u, hu, _⟩ := hWindow.2.2.1
  obtain ⟨ε, hε, hTests⟩ := hWindow.2.2.2
  have huBand := ((D.place.2.2.1 i.2.2) hu.2).2.le.trans hI
  have huDate : Canonical.StationPlacement.date (P.D (T.estimate r).val) u ∈ Ioo (b/12) (2*b) :=
    B.hit_date_bounds (B.covers (T.estimate r).property) (Ioo_subset_Ioc_self hu.1) huBand
  obtain ⟨hBefore, hNear⟩ := hTests u hu
  change 0 < D.date r i + s ∧ D.date r i + s < τ/2
  exact ⟨by linarith only [huDate.1, hNear, hWidth, D.pulseLaw.1, hs.1, haSmall, hb],
    by linarith only [huDate.2, hBefore, hε, D.pulseLaw.1, hs.2, haGap]⟩

end QG.Scalar.Measurements.Stations
