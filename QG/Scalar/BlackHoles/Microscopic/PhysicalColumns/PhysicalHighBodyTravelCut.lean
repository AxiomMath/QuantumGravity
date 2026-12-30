import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBandSupport

/-! One physical frequency cut for all high bodies through the original entry. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalHighBodyTravelCut

open BodyPlacement (nearestScale occupiedBands)
open PhysicalPolygonResidualSupport (Windows)
open private radius_pos radius_one_le mul_rpow_le nearestScale_one_le
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport
open private nearestScale_le_sixteen_mul markerBand_lower from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBandSupport
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

/-- A common frequency above the travelling legs for every allowed body
constant at the dyad. -/
def cutoff (j : ℕ) : ℝ := r j ^ (-4 / 5 : ℝ)

theorem travel_le_cutoff {s : QG.ScalarModel.BH.IdleLaw.Setting} {C : ℝ} (hw : Windows s C) :
    C * r s.1 ^ (-9 / 10 : ℝ) ≤ cutoff s.1 := by
  simpa only [cutoff, show (1 / 10 + -9 / 10 : ℝ) = -4 / 5 by norm_num] using
    (mul_rpow_le (a := -9 / 10) hw)

private theorem dyad_power_bounds {j : ℕ} (hj : 25 ≤ j) :
    (68 : ℝ) ≤ r j ^ (1 / 4 : ℝ) ∧ 2 < r j ^ (1 / 20 : ℝ) := by
  have hpow : (2 : ℝ) ^ 25 ≤ r j := pow_le_pow_right₀ (by norm_num) hj
  constructor
  · have he : ((68 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 68 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 68)]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) ((by norm_num : (68 : ℝ) ^ 4 ≤ 2 ^ 25).trans hpow)
      (by norm_num)
  · have he : ((2 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← he]
    exact Real.rpow_lt_rpow (by positivity) ((by norm_num : (2 : ℝ) ^ 20 < 2 ^ 25).trans_le hpow)
      (by norm_num)

/-- The same cut lies strictly below every frequency in the actual high
filling, marker, hard and stored-partner bands. The mass cap is that of
the original stationary entry and live setting together. -/
theorem cutoff_lt_occupiedBands {s : QG.ScalarModel.BH.IdleLaw.Setting} {C m : ℝ}
    (hj : 25 ≤ s.1) (hw : Windows s C) (hC : 0 < C)
    (hm : threshold s < m) (hM : m ≤ 4.2 * r s.1)
    {h : ℝ} (hb : h ∈ occupiedBands s m C) :
    cutoff s.1 < h := by
  let R := r s.1
  let a := nearestScale m
  obtain ⟨hscale, hgap⟩ := dyad_power_bounds hj
  have hR := radius_one_le s
  have hR₀ := radius_pos s
  have hm₁ : 1 ≤ m :=
    (Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le
  have ha : 1 ≤ a := nearestScale_one_le hm₁
  have haTop : a ≤ R ^ (5 / 4 : ℝ) := calc
    _ ≤ 16 * m := nearestScale_le_sixteen_mul hm₁
    _ ≤ 68 * R := by linarith only [hM, hR₀]
    _ ≤ R ^ (1 / 4 : ℝ) * R := mul_le_mul_of_nonneg_right hscale hR₀.le
    _ = _ := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← Real.rpow_add hR₀]
      congr 1
      norm_num
  have hsoft : R ^ (-3 / 4 : ℝ) ≤ a ^ (-3 / 5 : ℝ) := by
    have hm := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) haTop
      (by norm_num : (-3 / 5 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hR₀.le, show (5 / 4 * (-3 / 5) : ℝ) = -3 / 4 by norm_num] at hm
    exact hm
  have hcutSoft : cutoff s.1 < (1 / 2 : ℝ) * R ^ (-3 / 4 : ℝ) := by
    have hx := mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hR₀ (-4 / 5))
    rw [← Real.rpow_add hR₀, show (-4 / 5 + 1 / 20 : ℝ) = -3 / 4 by norm_num] at hx
    change R ^ (-4 / 5 : ℝ) < _
    linarith only [hx]
  have hcutOne : cutoff s.1 < 1 := hcutSoft.trans_le (by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num : (-3 / 4 : ℝ) ≤ 0)])
  rw [occupiedBands, ite_eq_left hm] at hb
  rcases hb with ((hf | hmarker) | hhard) | hpartner
  · have hflo := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (-3 / 5 : ℝ) ≤ -2 / 5)
    have hf' : a ^ (-2 / 5 : ℝ) ≤ h := hf.1
    exact hcutSoft.trans_le (by
      linarith only [hsoft, hflo, hf', Real.rpow_nonneg hR₀.le (-3 / 4)])
  · exact hcutSoft.trans_le
      ((mul_le_mul_of_nonneg_left hsoft (by norm_num)).trans (markerBand_lower ha hmarker))
  · have h25 : (25 : ℝ) ≤ threshold s := hw.hardFloor.trans
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (17 / 50 : ℝ) ≤ 9 / 10))
    have hh : m / 25 < h := hhard.1
    exact hcutOne.trans (by linarith only [h25, hm, hh])
  · have hCtop : C ≤ R ^ (2 / 5 : ℝ) := hw.bodyBound.trans
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 10 : ℝ) ≤ 2 / 5))
    have h1 : 1 ≤ R ^ (2 / 5 : ℝ) / C := (le_div_iff₀ hC).mpr (by simpa only [one_mul] using hCtop)
    exact hcutOne.trans_le (h1.trans hpartner.1)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}

/-- The selected stationary table supplies the mass cap for every level
at or below its actual entry. This is the common high/body travel cutoff
input for the stationary same-arm Gram. -/
theorem atKey (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (hj : 25 ≤ key.val.1) (hw : Windows key.val G.bodies.C) :
    G.bodies.C * r key.val.1 ^ (-9 / 10 : ℝ) ≤ cutoff key.val.1 ∧
    ∀ {m : ℕ}, m ≤ (A.table.atKey key).initial → threshold key.val < mass key.val m →
      ∀ h ∈ occupiedBands key.val (mass key.val m) G.bodies.C, cutoff key.val.1 < h := by
  have hR := radius_pos key.val
  have hmass₀ : 0 < key.val.2.1 :=
    (mul_pos (by norm_num : (0 : ℝ) < 0.45) hR).trans_le key.property.2.1.1
  have hspacing : 0 ≤ spacing key.val :=
    div_nonneg (by positivity) (mul_nonneg hmass₀.le (sq_nonneg _))
  have hEntry : mass key.val (A.table.atKey key).initial ≤ 2 * key.val.2.1 :=
    (A.atKey key).entryBand.2
  have hLive : key.val.2.1 ≤ 2.1 * r key.val.1 := key.property.2.1.2
  refine ⟨travel_le_cutoff hw, ?_⟩
  intro m hlevel hh h hband
  have hTop : mass key.val m ≤ 4.2 * r key.val.1 :=
    (mass_mono hspacing hlevel).trans (hEntry.trans (by linarith only [hLive]))
  exact cutoff_lt_occupiedBands hj hw (zero_lt_one.trans G.bodies.range.1) hh hTop hband


/-- Every occupied particle in the literal partner axis lies strictly
above the common travelling cutoff on its sector volume measure. -/
theorem partner_axis_above_cutoff (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (G : Feed p (A.table.atKey key)) (hj : 25 ≤ key.val.1) (hw : Windows key.val G.bodies.C)
    {m : ℕ} (hm : 0 < m) (hlevel : m ≤ (A.table.atKey key).initial)
    (hh : threshold key.val < mass key.val m) (j : Fin (dimension (A.table.atKey key).d m))
    (l : (A.table.atKey key).partnerFrame.Index) :
    BodyPlacement.Supported x (G.partner.axis m j l)
      (fun _ k _ => ∀ i, cutoff key.val.1 < frequency c (k i)) := by
  intro n
  filter_upwards [G.partner.whole m hm hh j l n] with k hk σ hσ i
  apply (atKey A key G hj hw).2 hlevel hh
  rw [occupiedBands, ite_eq_left hh]
  rcases (hk σ hσ).1 i with hfilling | ⟨_, hother⟩
  · exact Or.inl (Or.inl (Or.inl hfilling))
  · rcases hother with (hmarker | hhard) | hpartner
    · exact Or.inl (Or.inl (Or.inr hmarker))
    · exact Or.inl (Or.inr hhard)
    · exact Or.inr hpartner

end QG.Scalar.Microscopic.PhysicalHighBodyTravelCut
