import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

/-! Physical travelling height on the original stationary taper and ports. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)

namespace QG.Scalar.Microscopic.PhysicalStationaryTravelCover

private theorem inverse_radius_le (j : ℕ) : (r j)⁻¹ ≤ r j ^ (-9 / 10 : ℝ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num) : 1 ≤ r j) (by norm_num)

/-- A listed high-origin port lies below the same dyadic height in
both lists. Its rounding cost is at most one full physical cell. -/
theorem portBand_le {s : IdleLaw.Setting} (d : Mesh s)
    (hM : r s.1 / 3 ≤ s.2.1) (hL : 2 * Real.pi ≤ length₂ s)
    {m : ℕ} (hm : threshold s < mass s m) {k : Bin} (hk : listed d m k) :
    PartnerPorts.portBand d k.2 ⊆ Iic ((3 * d.high + 4) * r s.1 ^ (-9 / 10 : ℝ)) := by
  have hR : 0 < r s.1 := by unfold r; positivity
  have hM₀ : 0 < s.2.1 := (div_pos hR (by norm_num)).trans_le hM
  have hL₀ : 0 < length₂ s := (by positivity : 0 < 2 * Real.pi).trans_le hL
  have hspace : 0 < spacing s := div_pos (by positivity) (mul_pos hM₀ hL₀)
  have hs : spacing s ≤ 3 * (r s.1)⁻¹ := by
    calc
      spacing s ≤ (s.2.1)⁻¹ := by
        rw [spacing, ← one_div, div_le_div_iff₀ (mul_pos hM₀ hL₀) hM₀]
        simpa only [one_mul, mul_comm] using mul_le_mul_of_nonneg_right hL hM₀.le
      _ ≤ (r s.1 / 3)⁻¹ := (inv_le_inv₀ hM₀ (by positivity)).2 hM
      _ = 3 * (r s.1)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have htail : 0 < r s.1 ^ (-9 / 10 : ℝ) := Real.rpow_pos_of_pos hR _
  have hs' : spacing s ≤ 3 * r s.1 ^ (-9 / 10 : ℝ) :=
    hs.trans (mul_le_mul_of_nonneg_left (inverse_radius_le s.1) (by norm_num))
  have hhigh : 0 ≤ d.high := (d.allowed.2.1.trans d.allowed.2.2.1).le
  intro ω hω
  rw [stationaryPortBand_eq (d := d) hM₀ hL₀] at hω
  change ω ≤ _
  have hlisted := hk.2
  by_cases hmain : main d m
  · rw [ite_eq_left hmain] at hlisted
    have hmass : mass s k.2 ≤ 3 * d.high * r s.1 ^ (-9 / 10 : ℝ) := by
      calc
        mass s k.2 ≤ d.high / s.2.1 := (le_div_iff₀ hM₀).2 (by
          simpa only [mul_comm] using hlisted.2.2)
        _ ≤ d.high * (3 * (r s.1)⁻¹) := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hhigh
          calc
            (s.2.1)⁻¹ ≤ (r s.1 / 3)⁻¹ := (inv_le_inv₀ hM₀ (by positivity)).2 hM
            _ = 3 * (r s.1)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ 3 * d.high * r s.1 ^ (-9 / 10 : ℝ) := by
          rw [← mul_assoc, mul_comm d.high 3]
          exact mul_le_mul_of_nonneg_left (inverse_radius_le s.1) (by positivity)
    linarith only [hω.2, hmass, hs', htail]
  · rw [ite_eq_right hmain] at hlisted
    obtain ⟨_, _, a, ha, hk'⟩ := hlisted
    let y := (a : ℝ) * 2 * Real.pi / length₂ s
    have hy : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 0.1).trans ha.1
    have hpos : 0 < mass s m := (Real.rpow_pos_of_pos hR _).trans hm
    have hround := QG.Scalar.Records.nearest (y / (mass s m * spacing s))
      (div_nonneg hy (mul_pos hpos hspace).le)
    change Driven.nearest (y / (mass s m * spacing s)) = k.2 at hk'
    rw [hk', abs_le] at hround
    have hdiv : y / (mass s m * spacing s) * spacing s = y / mass s m := by field_simp
    have hmass := mul_le_mul_of_nonneg_right hround.2 hspace.le
    rw [sub_mul, hdiv] at hmass
    change mass s k.2 - y / mass s m ≤ 1 / 2 * spacing s at hmass
    have hy' : y ≤ 1 / 5 := by
      have h : y ≤ (0.2 : ℝ) := ha.2
      norm_num at h ⊢
      exact h
    have hprice : y / mass s m ≤ (1 / 5) * r s.1 ^ (-9 / 10 : ℝ) := by
      rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring, Real.rpow_neg hR.le]
      calc
        y / mass s m ≤ (1 / 5) / mass s m := div_le_div_of_nonneg_right hy' hpos.le
        _ ≤ (1 / 5) / threshold s := by
          exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hR _) hm.le
        _ = (1 / 5) * (r s.1 ^ (9 / 10 : ℝ))⁻¹ := by rfl
    have hnonneg : 0 ≤ 3 * d.high * r s.1 ^ (-9 / 10 : ℝ) := by positivity
    rw [add_mul]
    linarith only [hω.2, hmass, hprice, hs', htail, hnonneg]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The prescribed opening taper and every original listed high-origin
port are covered by one height. A larger body-band constant also
works at the same live key. -/
theorem eventually_cover :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ (d : Mesh l.val) (initial : ℕ) (C : ℝ), 3 * d.high + 4 ≤ C →
        TravelHeight.Covers d initial (openingFrequency l.val) C := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hthird := Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 3) hR
  have hlog := Real.tendsto_log_atTop.comp hthird
  filter_upwards [openingFrequency_support_eventually (show (0 : ℝ) < 1 / 10 by norm_num),
    hlog.eventually_ge_atTop (Real.sqrt (2 * Real.pi)),
    hthird.eventually_ge_atTop (1 : ℝ)]
    with j hχ hlog hlarge l hl d initial C hC
  have hM : r l.val.1 / 3 ≤ l.val.2.1 := by
    have h := l.property.2.1.1
    have hr : 0 < r l.val.1 := by unfold r; positivity
    linarith only [h, hr]
  have hlarge' : 1 ≤ r l.val.1 / 3 := hl.symm ▸ hlarge
  have hlog' : Real.sqrt (2 * Real.pi) ≤ Real.log l.val.2.1 :=
    (hl.symm ▸ hlog).trans (Real.log_le_log (zero_lt_one.trans_le hlarge') hM)
  have hL : 2 * Real.pi ≤ length₂ l.val := by
    rw [length₂, ← Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlog' 2
  have hhigh : 0 ≤ d.high := (d.allowed.2.1.trans d.allowed.2.2.1).le
  have hOne : 1 ≤ C := by linarith only [hC, hhigh]
  have hpow : 0 ≤ r l.val.1 ^ (-9 / 10 : ℝ) :=
    Real.rpow_nonneg (by unfold r; positivity) _
  refine ⟨?_, ?_⟩
  · intro ω hω
    have hω' := (hχ l.val hl hω).2
    rw [← hl, show (-1 : ℝ) + 1 / 10 = -9 / 10 by norm_num] at hω'
    calc
      ω ≤ r l.val.1 ^ (-9 / 10 : ℝ) := hω'
      _ ≤ C * r l.val.1 ^ (-9 / 10 : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hpow
  · intro m _ hm k hk ω hω
    exact (portBand_le d hM hL hm hk hω).trans (mul_le_mul_of_nonneg_right hC hpow)

open QG.Canonical.BH.IdleLaw (Feed)

theorem eventually_feed_cover {b : Radius} {p : Body.Calibration b}
    (A : PhysicalStationaryOpening.Family B) (G : ∀ l : Live B, Feed p (A.table.atKey l))
    (h : ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      3 * (A.table.atKey l).d.high + 4 ≤ (G l).bodies.C) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      let P := A.table.atKey l
      TravelHeight.Covers P.d P.initial P.join.χ (G l).bodies.C := by
  filter_upwards [eventually_cover (B := B), h] with j hc hC l hl
  exact hc l hl _ _ _ (hC l hl)

end QG.Scalar.Microscopic.PhysicalStationaryTravelCover
