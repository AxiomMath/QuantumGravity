import QG.Scalar.BlackHoles.Microscopic.Residence.OccupiedResidenceNet
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryResidenceBudget

/-! A strict quadratic entropy gap pays the half-net of the whole
occupied entrance at the radius-dependent residence tolerance. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic

open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

/-- A rank at most `exp entropy` fits in the residence menu
whenever the actual stationary score at entry exceeds `entropy`
by a fixed positive multiple of the squared dyadic scale. -/
theorem eventually_occupiedResidence_halfNet_budget
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j → ∀ (d : Mesh s) (m k : ℕ) (entropy : ℝ),
      (k : ℝ) ≤ Real.exp entropy → entropy + δ * r j ^ 2 ≤ d.rate * mass s m ^ 2 →
      ((5 ^ k : ℕ) : ℝ) ≤ (dimension d m : ℝ) *
        Real.exp ((dimension d m : ℝ) * (r j ^ (-p) * stationaryResidenceThreshold (r j)) / 32) := by
  let C := Real.log (256 * Real.log 5)
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1
  have hsmall := hR.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 2)).bound
      (show 0 < δ / (2 * (p + 2)) by positivity))
  filter_upwards [hlog, hsmall, hR.eventually_ge_atTop (2 * C / δ)]
    with j hlog hsmall hC s _ d m k entropy hk hm
  let R := r j
  let D : ℝ := dimension d m
  let y := Real.log R
  have hR₁ : 1 ≤ R := by unfold R r; exact one_le_pow₀ (by norm_num)
  have hR₀ := zero_lt_one.trans_le hR₁
  have hy : 1 ≤ y := hlog
  have hy₀ := zero_lt_one.trans_le hy
  have hRsq : R ≤ R ^ 2 := by nlinarith [mul_nonneg hR₀.le (sub_nonneg.mpr hR₁)]
  have hBudget : p * y + 2 * (Real.log y * y) + C ≤ δ * R ^ 2 := by
    have hC' : C ≤ δ * R ^ 2 / 2 := by
      have hh := (div_le_iff₀ hδ).mp (show 2 * C / δ ≤ R from hC)
      linarith [mul_le_mul_of_nonneg_left hRsq hδ.le]
    have hsmall' : y ^ 2 ≤ δ / (2 * (p + 2)) * R ^ 2 := by
      change ‖y ^ (2 : ℝ)‖ ≤ δ / (2 * (p + 2)) * ‖R ^ (2 : ℝ)‖ at hsmall
      simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg y),
        Real.norm_of_nonneg (sq_nonneg R)] using hsmall
    have hQuad : (p + 2) * y ^ 2 ≤ δ * R ^ 2 / 2 := by
      have hp₂ : 0 < p + 2 := by positivity
      have h := mul_le_mul_of_nonneg_left hsmall' hp₂.le
      calc
        _ ≤ (p+2) * (δ / (2 * (p+2)) * R ^ 2) := h
        _ = _ := by field_simp
    have hpy := mul_le_mul_of_nonneg_left
      (show y ≤ y ^ 2 by nlinarith [mul_nonneg hy₀.le (sub_nonneg.mpr hy)]) hp
    have hlogy : Real.log y * y ≤ y ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hy₀]) hy₀.le
    linarith only [hC', hQuad, hpy, hlogy]
  have hD₁ : 1 ≤ D := Nat.one_le_cast.mpr (dimension_pos d m)
  have hfloor := Nat.lt_floor_add_one (Real.exp (d.rate * mass s m ^ 2))
  change Real.exp (d.rate * mass s m ^ 2) < D + 1 at hfloor
  have hD : Real.exp (d.rate * mass s m ^ 2) / 2 ≤ D :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hfloor, hD₁])
  let b := p * y + 2 * (Real.log y * y)
  have ht : R ^ (-p) * stationaryResidenceThreshold R = Real.exp (-b) / 4 := by
    unfold stationaryResidenceThreshold
    rw [div_pow, ← Real.rpow_mul_natCast hR₀.le,
      Real.rpow_def_of_pos hR₀, Real.rpow_def_of_pos hR₀, ← mul_div_assoc, ← Real.exp_add]
    norm_num
    dsimp [b, y]
    ring
  have hs : (k : ℝ) * Real.log 5 ≤ D * (R ^ (-p) * stationaryResidenceThreshold R) / 32 := by
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hcon : entropy + C ≤ d.rate * mass s m ^ 2 - b := by
      dsimp [b]
      linarith only [hBudget, hm]
    calc
      _ ≤ Real.exp (entropy) * Real.log 5 := mul_le_mul_of_nonneg_right hk hlog5.le
      _ = Real.exp (entropy + C) / 256 := by
        rw [Real.exp_add, Real.exp_log (by positivity : 0 < 256 * Real.log 5)]
        ring
      _ ≤ Real.exp (d.rate * mass s m ^ 2 - b) / 256 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcon) (by norm_num)
      _ = (Real.exp (d.rate * mass s m ^ 2) / 2) * (R ^ (-p) * stationaryResidenceThreshold R) / 32 := by
        rw [ht, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by rw [ht]; positivity))
        (by norm_num)
  push_cast
  rw [show (5 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 5) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  exact (Real.exp_le_exp.mpr hs).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hD₁)

/-- The fixed entrance itself determines a normalized half-net that
fits the Haar budget under the strict rank margin. -/
theorem eventually_exists_occupiedResidence_halfNet
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ (d : Mesh s) (m : ℕ) (entropy : ℝ) (V : Type)
        [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V],
      (Module.finrank ℝ V : ℝ) ≤ Real.exp entropy →
      entropy + δ * r j ^ 2 ≤ d.rate * mass s m ^ 2 →
      ∃ Q : Finset V, Q.Nonempty ∧
        (Q.card : ℝ) ≤ (dimension d m : ℝ) *
          Real.exp ((dimension d m : ℝ) * (r j ^ (-p) * stationaryResidenceThreshold (r j)) / 32) ∧
        (∀ u ∈ Q, ‖u‖ = 1) ∧ ∀ v : V, ‖v‖ = 1 → ∃ u ∈ Q, ‖v-u‖ ≤ 1/2 := by
  filter_upwards [eventually_occupiedResidence_halfNet_budget hδ hp] with j hj s hs d m entropy V
    _ _ _ _ hRank hGap
  obtain ⟨Q, hQ, hcard, hnorm, hnet⟩ := exists_residenceHalfNet V
  exact ⟨Q, hQ, (Nat.cast_le.mpr hcard).trans
    (hj s hs d m (Module.finrank ℝ V) entropy hRank hGap), hnorm, hnet⟩

end QG.Scalar.Microscopic
