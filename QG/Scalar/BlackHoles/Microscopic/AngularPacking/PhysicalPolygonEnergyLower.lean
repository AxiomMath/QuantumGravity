import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeCarrier
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryBodyHeight
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBandSupport

/-! A linear lower energy band on both admitted residual pieces. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView QG.Canonical.BodyPlacement
open QG.Canonical.BH.IdleLaw (Live)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonEnergyLower

open QG.Scalar.Binding.HardLarge
  (bandSum_mono frequency_nonneg insert_energy nearestScale_one_le priceTarget_eq)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos)
open PhysicalPolygonResidualSupport (Windows)
open private width_le_of_level level_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeShell
open private nearestScale_le_sixteen_mul from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBandSupport

set_option autoImplicit false

private theorem energy_nonneg (c : Constants) {n : ℕ} (k : Shell n) :
    0 ≤ Body.energy c k := Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)

private theorem filling_price_lower {b : Radius} (p : Body.Calibration b)
    {m : ℝ} (hm : 1 ≤ m) :
    (Body.kappa p true) ^ (-8 / 3 : ℝ) / 16 * m ^ (5 / 3 : ℝ) ≤
      priceTarget p true m := by
  have hκ := price_kappa_pos p true
  have hRatio : (1 / 16 : ℝ) ≤ m / nearestScale m := by
    apply (le_div_iff₀ (zero_lt_one.trans_le (nearestScale_one_le hm))).2
    linarith only [nearestScale_le_sixteen_mul hm]
  rw [priceTarget_eq p hm]
  calc
    _ = (1 / 16 : ℝ) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * m ^ (5 / 3 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRatio (by positivity))
      (Real.rpow_nonneg (zero_le_one.trans hm) _)

private theorem high_energy_floor {c : Constants} {b : Radius} (p : Body.Calibration b)
    (s : IdleLaw.Setting) {m e τ C : ℝ} {n : ℕ} {k : Shell n} {σ : Spins n}
    (hm : threshold s < m) (hC : C ≤ r s.1 ^ (1 / 10 : ℝ))
    (hτ : τ ≤ 1 / 2048) (hs : EmissionRest.High c p s e m τ C k σ) :
    ((Body.kappa p true) ^ (-8 / 3 : ℝ) / 16) * r s.1 ^ (3 / 2 : ℝ) - 1 ≤ Body.energy c k := by
  have hOne := level_one_le hm
  have hR : 0 ≤ r s.1 := by unfold r; positivity
  have hκ : 0 < Body.kappa p true := price_kappa_pos p true
  have habs : |Body.bandSum c k (Body.filling (nearestScale m)) - priceTarget p true m| ≤
      C * m ^ (-1 + 2 * τ) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hs.2.2.2.2.2.2.2.2.2.1
  have herror : C * m ^ (-1 + 2 * τ) ≤ 1 :=
    width_le_of_level hm zero_le_one (by simpa only [one_mul] using hC) (by linarith)
  have hfill : priceTarget p true m - 1 ≤ Body.bandSum c k (Body.filling (nearestScale m)) :=
    by linarith only [(abs_le.mp (habs.trans herror)).1]
  have hsum : Body.bandSum c k (Body.filling (nearestScale m)) ≤ Body.energy c k := by
    simpa only [Body.bandSum, Set.mem_univ, ite_true, Body.energy] using
      bandSum_mono (c := c) k (subset_univ (Body.filling (nearestScale m)))
  have hmR : r s.1 ^ (3 / 2 : ℝ) ≤ m ^ (5 / 3 : ℝ) := by
    calc
      _ = (threshold s) ^ (5 / 3 : ℝ) := by
        unfold threshold
        rw [← Real.rpow_mul hR, show (9 / 10 : ℝ) * (5 / 3) = 3 / 2 by norm_num]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hR _) hm.le (by norm_num)
  calc
    _ ≤ priceTarget p true m - 1 := sub_le_sub_right
      ((mul_le_mul_of_nonneg_left hmR (by positivity)).trans (filling_price_lower p hOne)) 1
    _ ≤ _ := hfill.trans hsum

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius}

/-- A single positive lower constant works over all the stationary
family's live keys. The high branch uses the original filling price,
the low branch uses its residual floor, and the finite prefix uses the
same carrier reserve. -/
theorem inserted_energy_lower (A : PhysicalStationaryOpening.Family B) (p : Body.Calibration b) :
    ∃ L ∈ Ioc (0 : ℝ) 8, ∀ (s : Live B) {initial : ℕ} {e τ C : ℝ}
      (_ : τ ≤ 1 / 2048) (_ : Windows s.val C) {odd : Bool} {a : Row}
      (_ : a ∈ (A.table.atKey s).polygonChart.domain odd) {n : ℕ} {k : Shell n} {σ : Spins n},
        EmissionRest.Allowed c p s.val initial e τ C k σ →
        L * r s.val.1 ≤ Body.energy c (insertMomenta c odd ((A.table.atKey s).polygonChart.momenta a) k) := by
  let K := (Body.kappa p true) ^ (-8 / 3 : ℝ) / 16
  have hκ := price_kappa_pos p true
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hr
      |>.const_mul_atTop hK).eventually_ge_atTop (11 / 10 : ℝ))
  let H := Real.sqrt (Real.log (2.1 * r first))
  have hR1 (j : ℕ) : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hH : 0 < H := Real.sqrt_pos.mpr (Real.log_pos (by linarith only [hR1 first]))
  let L := min (1 / 10 : ℝ) (0.45 / (2 * H))
  have hL : 0 < L := lt_min (by norm_num) (div_pos (by norm_num) (by positivity))
  refine ⟨L, ⟨hL, (min_le_left _ _).trans (by norm_num)⟩, ?_⟩
  intro s initial e τ C hτ hw odd a ha n k σ hrest
  have hR (j : ℕ) : 0 < r j := zero_lt_one.trans_le (hR1 j)
  have hfloor := PhysicalStationaryBodyHeight.live_dyad_floor A s
  have hr25 : 9 ≤ r s.val.1 :=
    (by norm_num : (9 : ℝ) ≤ 2 ^ 25).trans (pow_le_pow_right₀ (by norm_num) hfloor)
  have hm : 1 < s.val.2.1 := by linarith only [hr25, s.property.2.1.1]
  have hres : 0 ≤ reserve s.val := div_nonneg (zero_le_one.trans hm.le)
    (Real.sqrt_nonneg _)
  have hCarrier := ((A.table.atKey s).polygonChart.regular odd a ha).2.1.1
  have ha0 : 0 ≤ a.energy := (by positivity : 0 ≤ reserve s.val / 2).trans hCarrier
  rw [insert_energy ha]
  by_cases ht : first ≤ s.val.1
  · suffices h : (1 / 10 : ℝ) * r s.val.1 ≤ Body.energy c k from
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hR _).le).trans (by linarith)
    rcases hrest with hLow | ⟨i, _, hi, hHigh⟩
    · simpa only [show (1 / 10 : ℝ) = 0.1 by norm_num] using hLow.2.1.1
    have hl := high_energy_floor p s.val hi hw.bodyBound hτ hHigh
    change K * r s.val.1 ^ (3 / 2 : ℝ) - 1 ≤ Body.energy c k at hl
    have hG : (11 / 10 : ℝ) * r s.val.1 ≤ K * r s.val.1 ^ (3 / 2 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (hfirst s.val.1 ht) (hR s.val.1).le
      change (11 / 10 : ℝ) * r s.val.1 ≤ (K * r s.val.1 ^ (1 / 2 : ℝ)) * r s.val.1 at hh
      rw [mul_assoc, ← Real.rpow_add_one (hR _).ne',
        show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] at hh
      exact hh
    linarith only [hG, hl, hR1 s.val.1]
  · have hSmall : r s.val.1 ≤ r first := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_ge ht)
    have hlog : Real.sqrt (Real.log s.val.2.1) ≤ H := by
      apply Real.sqrt_le_sqrt
      exact Real.log_le_log (zero_lt_one.trans hm)
        (s.property.2.1.2.trans (mul_le_mul_of_nonneg_left hSmall (by norm_num)))
    have hden : 0 < Real.sqrt (Real.log s.val.2.1) := Real.sqrt_pos.mpr (Real.log_pos hm)
    have hLr : L * r s.val.1 ≤ reserve s.val / 2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (hR _).le).trans ?_
      unfold reserve
      rw [div_div]
      calc
        _ = (0.45 * r s.val.1) / (2 * H) := by ring
        _ ≤ s.val.2.1 / (2 * H) := div_le_div_of_nonneg_right s.property.2.1.1 (by positivity)
        _ ≤ s.val.2.1 / (Real.sqrt (Real.log s.val.2.1) * 2) :=
          div_le_div_of_nonneg_left (zero_le_one.trans hm.le) (by positivity) (by linarith)
    exact hLr.trans (hCarrier.trans (le_add_of_nonneg_right (energy_nonneg c k)))

end QG.Scalar.Microscopic.PhysicalPolygonEnergyLower
