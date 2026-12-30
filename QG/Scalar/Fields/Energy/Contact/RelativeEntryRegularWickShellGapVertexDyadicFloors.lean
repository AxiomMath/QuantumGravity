import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual count threshold gives both dyadic floors uniformly over the stages. -/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace QG.Scalar.Fields

/-- The stage length used in the signed-gap regulator. -/
def wickVertexDyadicStageLength (j : ℝ) : ℝ := 2 + Real.log (1 + Real.log j)

/-- The floor of the actual count scale, together with the exterior
annihilation's one extra leg, gives both lower energies of the defect. -/
theorem wickVertexDyadic_countFloors {ħ r j ℓ : ℝ} (hħ : 0 ≤ ħ) (hr : 0 < r) (hℓ : 0 < ℓ) :
    let m := ⌊r^2 * j^(-1/8 : ℝ)⌋₊
    let e := ħ / (24*r*ℓ)
    ħ*r*j^(-1/8 : ℝ)/(24*ℓ) ≤ e*((m : ℝ)+1) ∧
      ħ^2*j^(-1/8 : ℝ)/(24*ℓ)^2 ≤ e^2*((m : ℝ)+1) := by
  intro m e
  have hm : r^2 * j^(-1/8 : ℝ) ≤ (m : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have he : 0 ≤ e := div_nonneg hħ (by positivity)
  constructor
  · calc
      _ = e * (r^2 * j^(-1/8 : ℝ)) := by dsimp [e]; field_simp [hr.ne', hℓ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hm he
  · calc
      _ = e^2 * (r^2 * j^(-1/8 : ℝ)) := by dsimp [e]; field_simp [hr.ne', hℓ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg e)

/-- Beyond a common radius, every stage allowed by the logarithmic bound has first-energy
floor at least the square root of the shell radius. -/
theorem wickVertexDyadic_firstFloor_late {ħ : ℝ} (hħ : 0 < ħ) :
    ∀ᶠ r : ℝ in atTop, ∀ j : ℝ, 3 ≤ j → j ≤ 1 + Real.log (1+r) →
      Real.sqrt r ≤ ħ*r*j^(-1/8 : ℝ)/(24*wickVertexDyadicStageLength j) := by
  let ε := Real.sqrt (ħ/192)
  have hε : 0 < ε := Real.sqrt_pos_of_pos (by positivity)
  have hεSq : ε^2 = ħ/192 := Real.sq_sqrt (by positivity)
  have hLog := (isLittleO_log_rpow_atTop (r := 1/4) (by norm_num)).def hε
  have hConst : ∀ᶠ r : ℝ in atTop, (1 + Real.log 2)/ε ≤ r^(1/4 : ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ)))) _
  have hRadius := eventually_ge_atTop (1 : ℝ)
  filter_upwards [hLog, hConst, hRadius] with r hlog hconst hr j hj hjmax
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hj₀ : 0 < j := by linarith
  have hlog' : Real.log r ≤ ε * r^(1/4 : ℝ) := by
    have hPowNonneg : 0 ≤ r^(1/4 : ℝ) := Real.rpow_nonneg hr₀.le _
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg hPowNonneg] using hlog)
  have hconst' : 1 + Real.log 2 ≤ ε * r^(1/4 : ℝ) := by
    exact (mul_comm _ ε ▸ (div_le_iff₀ hε).1 hconst)
  have hjr : j ≤ 2 * ε * r^(1/4 : ℝ) := by
    have hlog₂ : Real.log (1+r) ≤ Real.log (2*r) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hr₀.ne'] at hlog₂
    linarith
  have hLogJ : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hEll : 0 < wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  have hEllJ : wickVertexDyadicStageLength j ≤ 2*j := by
    unfold wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by linarith),
      Real.log_le_sub_one_of_pos hj₀]
  have hpow : j^(1/8 : ℝ) ≤ j := by
    calc
      _ ≤ j^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = j := Real.rpow_one j
  have hSq : (r^(1/4 : ℝ))^2 = Real.sqrt r := by
    rw [← Real.rpow_mul_natCast hr₀.le, Real.sqrt_eq_rpow]
    norm_num
  have hCost : wickVertexDyadicStageLength j * j^(1/8 : ℝ) ≤ ħ/24 * Real.sqrt r := by
    calc
      _ ≤ (2*j)*j := mul_le_mul hEllJ hpow (by positivity) (by positivity)
      _ ≤ 2*(2 * ε * r^(1/4 : ℝ))^2 := by
        nlinarith [(sq_le_sq₀ hj₀.le (by positivity)).2 hjr]
      _ = _ := by rw [mul_pow, mul_pow, hεSq, hSq]; ring
  have hR : Real.sqrt r * Real.sqrt r = r := by rw [← pow_two, Real.sq_sqrt hr₀.le]
  have hJ : 0 < j^(1/8 : ℝ) := Real.rpow_pos_of_pos hj₀ _
  rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg hj₀.le, ← div_eq_mul_inv, div_div]
  apply (le_div_iff₀ (mul_pos hJ (mul_pos (by norm_num) hEll))).2
  calc
    Real.sqrt r * (j^(1/8 : ℝ) * (24 * wickVertexDyadicStageLength j)) =
        24 * Real.sqrt r * (wickVertexDyadicStageLength j * j^(1/8 : ℝ)) := by ring
    _ ≤ (24 * Real.sqrt r) * (ħ/24 * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hCost (by positivity)
    _ = ħ*r := by rw [show 24 * Real.sqrt r * (ħ/24 * Real.sqrt r) = ħ * (Real.sqrt r * Real.sqrt r) by ring, hR]

end QG.Scalar.Fields
