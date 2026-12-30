import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Low-frequency power and entropy bounds for a single mode on a frequency cell. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ENNReal Topology

namespace QG.Scalar.Barriers

private theorem beta_pos : 0 < 8 * Real.pi := by positivity

private theorem lowCell_denom_pos {z : ℝ} (hz : 0 < z) :
    0 < Real.exp (8 * Real.pi * z) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos beta_pos hz))

/-- The weighted thermal factor, extended by its right limit at zero. -/
def lowThermalRatio (z : ℝ) : ℝ :=
  if z = 0 then (8 * Real.pi)⁻¹ else z * thermal z

theorem lowThermalRatio_tendsto_zero :
    Tendsto (fun z : ℝ => z * thermal z) (𝓝[>] 0) (𝓝 ((8 * Real.pi)⁻¹)) := by
  have hd : HasDerivAt (fun z : ℝ => Real.exp (8 * Real.pi * z)) (8 * Real.pi) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (8 * Real.pi)).exp)
  have hs := hd.tendsto_slope_zero_right.inv₀ beta_pos.ne'
  refine hs.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with z hz
  simp [thermal, smul_eq_mul, mul_comm]

theorem lowThermalRatio_antitone : AntitoneOn lowThermalRatio (Ici 0) := by
  intro l hl z hz hlz
  change 0 ≤ l at hl
  change 0 ≤ z at hz
  by_cases hz0 : z = 0
  · have hl0 : l = 0 := le_antisymm (hz0 ▸ hlz) hl
    simp [lowThermalRatio, hz0, hl0]
  have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  by_cases hl0 : l = 0
  · simp only [lowThermalRatio, hz0, hl0, ite_true, thermal, ← div_eq_mul_inv]
    rw [← one_div]
    apply (div_le_div_iff₀ (lowCell_denom_pos hzpos) beta_pos).mpr
    linarith [Real.add_one_le_exp (8 * Real.pi * z)]
  · have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    have hs := convexOn_exp.secant_mono (a := 0) (x := 8 * Real.pi * l) (y := 8 * Real.pi * z)
      (mem_univ _) (mem_univ _) (mem_univ _) (mul_pos beta_pos hlpos).ne'
      (mul_pos beta_pos hzpos).ne' (mul_le_mul_of_nonneg_left hlz beta_pos.le)
    simp only [Real.exp_zero, sub_zero] at hs
    have hp := (div_le_div_iff₀ (mul_pos beta_pos hlpos) (mul_pos beta_pos hzpos)).mp hs
    simp only [lowThermalRatio, hz0, hl0, thermal, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (lowCell_denom_pos hzpos) (lowCell_denom_pos hlpos)).mpr
    refine le_of_mul_le_mul_left ?_ beta_pos
    linear_combination hp

private theorem thermal_antitone_pos {l z : ℝ} (hl : 0 < l) (hlz : l ≤ z) :
    thermal z ≤ thermal l := by
  unfold thermal
  apply inv_anti₀ (lowCell_denom_pos hl)
  exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlz beta_pos.le)) 1

private theorem boson_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt boson (Real.log (1 + r) - Real.log r) r := by
  have hplus := (hasDerivAt_id r).const_add 1
  have hp := hplus.mul (hplus.log (show 1 + r ≠ 0 by positivity))
  have hr' := (hasDerivAt_id r).mul ((hasDerivAt_id r).log hr.ne')
  convert hp.sub hr' using 1
  · rfl
  · simp only [id]
    field_simp
    ring

theorem boson_monotone_pos : MonotoneOn boson (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun r hr => (boson_hasDerivAt hr).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun r hr => (boson_hasDerivAt hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    exact fun r hr => by
      rw [(boson_hasDerivAt hr).deriv]
      exact sub_nonneg.mpr (Real.log_le_log hr (le_add_of_nonneg_left zero_le_one))

/-- Positive transfer lower bounds yield this transmission estimate across a cell.
A nonpositive lower bound supplies no estimate. -/
def LowCellTransmission (F : Barrier) (i : ModeIndex) (l h C : ℝ) : Prop :=
  0 < C → ∀ z ∈ Ioc l h, Γ F i.type i.degree z ≤ 8 * z ^ 2 / C ^ 2

/-- Pointwise power cap before division by 2π. -/
def lowCellPowerCap (l h C : ℝ) : ℝ :=
  lowThermalRatio l * (if 0 < C then min 1 (8 * h ^ 2 / C ^ 2) else 1)

/-- The finite occupation cap, with none when both source bounds are infinite. -/
def lowCellOccupationCap (l h C : ℝ) : Option ℝ :=
  if 0 < C then
    let transfer := (8 * h / C ^ 2) * lowThermalRatio l
    some (if l = 0 then transfer else min (thermal l) transfer)
  else if l = 0 then none else some (thermal l)

/-- The cell power budget, including its Lebesgue length and the normalization. -/
def lowCellPowerBudget (l h C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (h - l) * ENNReal.ofReal (lowCellPowerCap l h C / (2 * Real.pi))

/-- The cell entropy budget, with an infinite cap when both occupation bounds are absent. -/
def lowCellEntropyBudget (l h C : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (h - l) * (lowCellOccupationCap l h C).elim ⊤
    (fun r => ENNReal.ofReal (boson r / (2 * Real.pi)))

theorem lowCell_power_le (F : Barrier) (i : ModeIndex) {l h C z : ℝ} (hl : 0 ≤ l)
    (hC : LowCellTransmission F i l h C) (hz : z ∈ Ioc l h) :
    z * occupation F i z ≤ lowCellPowerCap l h C := by
  have hzpos : 0 < z := hl.trans_lt hz.1
  have hratio : z * thermal z ≤ lowThermalRatio l := by
    simpa [lowThermalRatio, hzpos.ne'] using lowThermalRatio_antitone hl hzpos.le hz.1.le
  have hΓ := transmission_bounds F i.high hzpos
  rw [lowCellPowerCap, occupation, mul_left_comm]
  have hb : Γ F i.type i.degree z ≤ if 0 < C then min 1 (8 * h ^ 2 / C ^ 2) else 1 := by
    split_ifs with hCpos
    · refine le_min hΓ.2 ((hC hCpos z hz).trans ?_)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzpos.le hz.2 2) (by norm_num)) (sq_nonneg C)
    · exact hΓ.2
  rw [mul_comm (Γ F i.type i.degree z)]
  exact mul_le_mul hratio hb hΓ.1.le ((mul_nonneg hzpos.le (thermal_pos hzpos).le).trans hratio)

theorem lowCell_occupation_le (F : Barrier) (i : ModeIndex) {l h C z r : ℝ} (hl : 0 ≤ l)
    (hC : LowCellTransmission F i l h C) (hz : z ∈ Ioc l h)
    (hr : lowCellOccupationCap l h C = some r) : occupation F i z ≤ r := by
  have hzpos : 0 < z := hl.trans_lt hz.1
  have ht (hlpos : 0 < l) : occupation F i z ≤ thermal l := calc
    _ ≤ thermal z := by
      unfold occupation
      simpa using mul_le_mul_of_nonneg_right (transmission_bounds F i.high hzpos).2 (thermal_pos hzpos).le
    _ ≤ thermal l := thermal_antitone_pos hlpos hz.1.le
  have htransfer (hCpos : 0 < C) :
      occupation F i z ≤ (8 * h / C ^ 2) * lowThermalRatio l := by
    have hratio : z * thermal z ≤ lowThermalRatio l := by
      simpa [lowThermalRatio, hzpos.ne'] using lowThermalRatio_antitone hl hzpos.le hz.1.le
    have hfactor := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz.2 (show (0 : ℝ) ≤ 8 by norm_num)) (sq_nonneg C)
    have hfactor_nonneg : 0 ≤ 8 * z / C ^ 2 := by positivity
    calc
      _ ≤ (8 * z ^ 2 / C ^ 2) * thermal z :=
        mul_le_mul_of_nonneg_right (hC hCpos z hz) (thermal_pos hzpos).le
      _ = (8 * z / C ^ 2) * (z * thermal z) := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul hfactor hratio (mul_nonneg hzpos.le (thermal_pos hzpos).le)
        (hfactor_nonneg.trans hfactor)
  by_cases hCpos : 0 < C <;> by_cases hl0 : l = 0 <;>
    simp [lowCellOccupationCap, hCpos, hl0] at hr
  · rw [← hr]
    simpa only [hl0] using htransfer hCpos
  · exact hr ▸ le_min (ht (lt_of_le_of_ne hl (Ne.symm hl0))) (htransfer hCpos)
  · exact hr ▸ ht (lt_of_le_of_ne hl (Ne.symm hl0))

theorem lowCell_power_integral_le (F : Barrier) (i : ModeIndex) {l h C : ℝ} (hl : 0 ≤ l)
    (hC : LowCellTransmission F i l h C) :
    (∫⁻ z in Ioc l h, ENNReal.ofReal (z * occupation F i z / (2 * Real.pi))) ≤
      lowCellPowerBudget l h C := by
  calc
    _ ≤ ∫⁻ _ in Ioc l h, ENNReal.ofReal (lowCellPowerCap l h C / (2 * Real.pi)) :=
      setLIntegral_mono' measurableSet_Ioc fun z hz =>
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (lowCell_power_le F i hl hC hz) (by positivity))
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm, lowCellPowerBudget]

theorem lowCell_entropy_integral_le (F : Barrier) (i : ModeIndex) {l h C : ℝ} (hl : 0 ≤ l)
    (hC : LowCellTransmission F i l h C) :
    (∫⁻ z in Ioc l h, ENNReal.ofReal (boson (occupation F i z) / (2 * Real.pi))) ≤
      lowCellEntropyBudget l h C := by
  let bound := (lowCellOccupationCap l h C).elim (⊤ : ℝ≥0∞)
    (fun r => ENNReal.ofReal (boson r / (2 * Real.pi)))
  calc
    _ ≤ ∫⁻ _ in Ioc l h, bound := setLIntegral_mono' measurableSet_Ioc fun z hz => by
      cases hcap : lowCellOccupationCap l h C with
      | none => simp [bound, hcap]
      | some r =>
        have hle := lowCell_occupation_le F i hl hC hz hcap
        have ho := occupation_pos F i (hl.trans_lt hz.1)
        have hb := boson_monotone_pos ho (ho.trans_le hle) hle
        simpa [bound, hcap] using ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hb
          (show 0 ≤ 2 * Real.pi by positivity))
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, mul_comm]
      rfl

end QG.Scalar.Barriers
