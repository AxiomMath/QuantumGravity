import QG.Scalar.BlackHoles.Binding.MovingFibres.HardPlaced
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SharpEntry
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyShift
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryBodyHeight

/-! Ordinary energy on the actual inserted polygon generators at every live dyad. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Canonical.BodyPlacement (nearestScale)
open QG.Scalar.Binding.HardLarge
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPolygonEnergyUpper

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {price : Body.Calibration b}

private theorem nearest_ratio_le {M : ℝ} (hM : 1 ≤ M) : M / nearestScale M ≤ 16 := by
  let q := Real.sqrt (Real.sqrt M)
  let j := ⌊q⌋₊
  have hj : (1 : ℝ) ≤ (j : ℝ) := by
    have hjNat : 1 ≤ j :=
      Nat.le_floor (by simpa only [Nat.cast_one] using
        Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hM))
    exact_mod_cast hjNat
  have hq : q < (j : ℝ) + 1 := Nat.lt_floor_add_one q
  have hq4 : q ^ 4 = M := by
    dsimp only [q]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg M),
      Real.sq_sqrt (zero_le_one.trans hM)]
  have hj4 : M ≤ 16 * (j : ℝ) ^ 4 := calc
    M = q ^ 4 := hq4.symm
    _ ≤ (2 * (j : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hq.le.trans (by linarith only [hj])) 4
    _ = _ := by ring
  have hnearest : (j : ℝ) ^ 4 ≤ nearestScale M := by
    rw [QG.Scalar.Binding.nearestScale_eq (zero_le_one.trans hM)]
    split_ifs
    · exact le_rfl
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ j) 4
  exact (div_le_iff₀ (zero_lt_one.trans_le (nearestScale_one_le hM))).2
    (hj4.trans (mul_le_mul_of_nonneg_left hnearest (by norm_num)))

/-- Uniform coefficient for the ordinary energy, including the inserted carrier. -/
def upperConstant (price : Body.Calibration b) : ℝ :=
  11 + (16 * (Body.kappa price true) ^ (-8 / 3 : ℝ) + 28) * (2.1 : ℝ) ^ (5 / 3 : ℝ)

theorem upperConstant_pos (price : Body.Calibration b) : 0 < upperConstant price := by
  have hκ := price_kappa_pos price true
  unfold upperConstant
  positivity

private theorem high_energy_le_power {s : IdleLaw.Setting} {e M τ C : ℝ}
    {n : ℕ} {k : Shell n} {σ : Spins n}
    (hs : threshold s < M) (hC : C ≤ r s.1 ^ (1 / 10 : ℝ)) (hτ : τ ≤ 1 / 2048)
    (hHigh : EmissionRest.High c price s e M τ C k σ) :
    Body.energy c k ≤ (16 * (Body.kappa price true) ^ (-8 / 3 : ℝ) + 28) *
      M ^ (5 / 3 : ℝ) := by
  have hR : 1 ≤ r s.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  have hM : 1 ≤ M := (Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hs.le
  have hPower : 1 ≤ M ^ (5 / 3 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have hRem : M ^ (10 / 9 : ℝ) ≤ M ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hκ := price_kappa_pos price true
  have hPrice : priceTarget price true M ≤
      16 * (Body.kappa price true) ^ (-8 / 3 : ℝ) * M ^ (5 / 3 : ℝ) := by
    rw [priceTarget_eq price hM]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (nearest_ratio_le hM) (by positivity)) (by positivity)
  have hEnergy : Body.energy c k ≤ priceTarget price true M + 14 +
      14 * M ^ (10 / 9 : ℝ) := by
    have h := high_energy hs (zero_le_one : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hC) hτ hHigh
    norm_num at h ⊢
    exact h
  rw [add_mul]
  linarith only [hEnergy, hPrice, hPower, hRem]

variable (S : PhysicalStationaryOpening.Family B) (G : ∀ s : Live B, Feed price (S.table.atKey s))
  (hw : ∀ s : Live B, PhysicalPolygonResidualSupport.Windows s.val (G s).bodies.C)

/-- Every allowed residual shell in the actual chart satisfies the same
bound after insertion, uniformly in the live key and all shell sizes. -/
theorem inserted_energy_le (s : Live B) (hWidth : (G s).bodies.C ≤ r s.val.1 ^ (1 / 10 : ℝ))
    {odd : Bool} {a : Row}
    (ha : a ∈ (S.table.atKey s).polygonChart.domain odd)
    {n : ℕ} {k : Shell n} {σ : Spins n} {e : ℝ}
    (hAllowed : EmissionRest.Allowed c price s.val (S.table.atKey s).initial e
      (G s).bodies.τ (G s).bodies.C k σ) :
    Body.energy c (insertMomenta c odd ((S.table.atKey s).polygonChart.momenta a) k) ≤
      upperConstant price * r s.val.1 ^ (5 / 3 : ℝ) := by
  have hR : 1 ≤ r s.val.1 := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR₀ := zero_lt_one.trans_le hR
  have hκ := price_kappa_pos price true
  have hRpow : r s.val.1 ≤ r s.val.1 ^ (5 / 3 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 : ℝ) ≤ 5 / 3))
  have hBounds := QG.Scalar.Binding.SharpEntry.bounds_of_dyad_ge_five S.table
    ((by decide : (5 : ℕ) ≤ 25).trans (PhysicalStationaryBodyHeight.live_dyad_floor S s)) s rfl
  have hCarrier : a.energy ≤ 5 * r s.val.1 :=
    (((S.table.atKey s).polygonChart.regular odd a ha).2.1.2).trans hBounds.1
  rw [insert_energy ha, upperConstant, add_mul]
  rcases hAllowed with hLow | ⟨j, hj, hs, hHigh⟩
  · have hE := hLow.2.1.2
    have hNonneg : 0 ≤
        (16 * (Body.kappa price true) ^ (-8 / 3 : ℝ) + 28) *
          (2.1 : ℝ) ^ (5 / 3 : ℝ) * r s.val.1 ^ (5 / 3 : ℝ) := by positivity
    linarith only [hCarrier, hE, hRpow, hNonneg]
  · have hM₀ : 0 ≤ mass s.val j :=
      (Real.rpow_nonneg (zero_le_one.trans hR) (9 / 10 : ℝ)).trans hs.le
    have hM : mass s.val j ≤ (2.1 : ℝ) * r s.val.1 := (hBounds.2 j hj).trans s.property.2.1.2
    have hPower := Real.rpow_le_rpow hM₀ hM (by norm_num : (0 : ℝ) ≤ 5 / 3)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2.1) (zero_le_one.trans hR)] at hPower
    have hE := (high_energy_le_power hs hWidth (G s).bodies.range.2.2 hHigh).trans
      (mul_le_mul_of_nonneg_left hPower (by positivity))
    rw [← mul_assoc] at hE
    linarith only [hCarrier, hE, hRpow, hR]

/-- At every copy depth the actual generator wave obeys the same ordinary
energy cap almost everywhere in the chart rows and residual Lebesgue shell. -/
theorem generators_energy_upper (s : Live B) (depth : ℕ) {v : x.H.E}
    (hv : v ∈ (PhysicalPolygonCopyShift.copies S G hw s).generators depth) (odd : Bool) :
    ∀ᵐ a ∂rows (S.table.atKey s).frame.μ odd, a ∈ (S.table.atKey s).polygonChart.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        let q := insertMomenta c odd ((S.table.atKey s).polygonChart.momenta a) k
        x.F.wave (16 + scalarCount odd + n) v q (insertSpins odd t σ) ≠ 0 →
          Body.energy c q ≤ upperConstant price * r s.val.1 ^ (5 / 3 : ℝ) := by
  obtain ⟨g, hg, z, profile, _, hPlaced⟩ := hv
  filter_upwards [placed_wave_support hg hPlaced odd] with a ha
  intro hDom n
  filter_upwards [ha hDom n] with k hk σ t q hWave
  exact inserted_energy_le S G s (hw s).bodyBound hDom (hk σ t hWave).2

end QG.Scalar.Microscopic.PhysicalPolygonEnergyUpper
