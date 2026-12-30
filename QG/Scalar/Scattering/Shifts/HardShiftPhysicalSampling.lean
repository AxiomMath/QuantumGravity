import QG.Scalar.Scattering.Shifts.HardShiftChart
import QG.Scalar.Scattering.Shifts.HardShiftGeometry
import QG.Scalar.Scattering.Shifts.HardShiftSamplingSchur

/-! Physical row and column prices of each selected hard-leg sample,
expressed in the outgoing two-boost chart and incoming total energy. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

def hardShiftBaseEnergy (k : Shell 3) (i : Fin 2) : ℝ :=
  energy k - radius k * emissionAngle k i

def hardShiftJitterSlope (c : Constants) (k : Shell 3) : ℝ :=
  radius k / logFactor c k

theorem hardShift_shiftedEnergy_affine (c : Constants) (k : Shell 3)
    (i : Fin 2) (b : ℝ) :
    (Canonical.HardShift.shifted c k i b).1 = hardShiftBaseEnergy k i + hardShiftJitterSlope c k * b := by
  unfold Canonical.HardShift.shifted hardShiftBaseEnergy hardShiftJitterSlope
  simp only [div_eq_mul_inv]
  ring

theorem hardShift_physicalJitter_pushforward (c : Constants) (k : Shell 3)
    (i : Fin 2) (hk : k 2 ≠ 0) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ b : ℝ, ENNReal.ofReal (jitter b) * F (Canonical.HardShift.shifted c k i b).1) =
      ∫⁻ e : ℝ, hardShiftEnergyDensity (hardShiftBaseEnergy k i) (hardShiftJitterSlope c k) e * F e := by
  simp_rw [hardShift_shiftedEnergy_affine]
  apply hardShiftEnergyDensity_pushforward _ _ hF
  apply div_pos (norm_pos_iff.mpr hk)
  unfold logFactor
  positivity

private theorem hardShift_logFactor_slab (c : Constants) {h e : ℝ}
    (hh : 0 < h) (hc : 2*h ≤ c.mass) (he : e ∈ Icc h (2*h)) :
    1 ≤ 1 + |Real.log (e/c.mass)| ∧
      1 + |Real.log (e/c.mass)| ≤ 1 + |Real.log (h/c.mass)| := by
  have hc₀ : 0 < c.mass := hh.trans_le (by linarith)
  have he₀ := hh.trans_le he.1
  have hh₁ : h / c.mass ≤ 1 := (div_le_one hc₀).mpr (by linarith)
  have he₁ : e / c.mass ≤ 1 := (div_le_one hc₀).mpr (he.2.trans hc)
  rw [abs_of_nonpos (Real.log_nonpos (div_nonneg he₀.le hc₀.le) he₁),
    abs_of_nonpos (Real.log_nonpos (div_nonneg hh.le hc₀.le) hh₁)]
  have hlog := Real.log_le_log (div_pos hh hc₀) (div_le_div_of_nonneg_right he.1 hc₀.le)
  exact ⟨by linarith only [Real.log_nonpos (div_nonneg he₀.le hc₀.le) he₁], by linarith only [hlog]⟩

/-- The sampled density in the physical three-body coordinates. It is
defined over the entire positive energy chart for the purpose of an
absolute majorant, even where the marked output mask is zero. -/
def hardShiftChartDensity (c : Constants) (v q : Space3) (i : Fin 2)
    (e : ℝ) (n : Angle) (t : ℝ) (n₀ : Angle) : ℝ≥0∞ :=
  let r := ‖q‖
  let β := e - r * emissionAngle (hardShiftTriple (e,v) q n) i
  let s := r / (1 + |Real.log (e/c.mass)|)
  hardShiftEnergyDensity β s t * ENNReal.ofReal (angular (r/e) n.val n₀)

theorem hardShiftChartDensity_eq (c : Constants) {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (i : Fin 2) (n : Angle) (t : ℝ) (n₀ : Angle) :
    let k := hardShiftTriple P q n
    hardShiftChartDensity c P.2 q i P.1 n t n₀ =
      hardShiftEnergyDensity (hardShiftBaseEnergy k i) (hardShiftJitterSlope c k) t *
        ENNReal.ofReal (angular (ratio k) (direction k) n₀) := by
  dsimp only
  have hE : energy (hardShiftTriple P q n) = P.1 :=
    congrArg Prod.fst (hardShiftTriple_total hP hq n)
  have hq' : hardShiftTriple P q n 2 = q := Fin.snoc_last _ _
  have hR : radius (hardShiftTriple P q n) = ‖q‖ := congrArg Norm.norm hq'
  rw [hardShiftTriple_direction hP hq n]
  simp only [hardShiftChartDensity, hardShiftBaseEnergy, hardShiftJitterSlope, ratio, logFactor,
    scale, hE, hR, Prod.eta]

theorem hardShiftChartDensity_row (c : Constants) (v q : Space3) (hq : q ≠ 0)
    (i : Fin 2) (e : ℝ) (n : Angle) :
    ∫⁻ n₀, ∫⁻ t, hardShiftChartDensity c v q i e n t n₀
      ∂(volume : Measure ℝ) ∂phaseTwo = 1 := by
  let base := e - ‖q‖ * emissionAngle (hardShiftTriple (e,v) q n) i
  let s := ‖q‖ / (1 + |Real.log (e/c.mass)|)
  have hs : 0 < s := div_pos (norm_pos_iff.mpr hq) (by positivity)
  change (∫⁻ n₀, ∫⁻ t, hardShiftEnergyDensity base s t *
    ENNReal.ofReal (angular (‖q‖/e) n.val n₀) ∂volume ∂phaseTwo) = _
  calc
    _ = ∫⁻ n₀, ENNReal.ofReal (angular (‖q‖/e) n.val n₀) ∂phaseTwo := by
      apply lintegral_congr
      intro n₀
      have hp : Measurable (fun t : ℝ => (base, s, t)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have hdom := measurable_hardShiftEnergyDensity.comp hp
      change Measurable (fun t => hardShiftEnergyDensity base s t) at hdom
      rw [lintegral_mul_const _ hdom, hardShiftEnergyDensity_lintegral base hs, one_mul]
    _ = _ := hardShift_angular_lintegral _ _

theorem hardShiftChartDensity_column (c : Constants) (v q : Space3) (hq : q ≠ 0)
    (i : Fin 2) {h : ℝ} (hh : 0 < h) (hc : 2*h ≤ c.mass) (t : ℝ) (n₀ : Angle) :
    ∫⁻ e in Icc h (2*h), ∫⁻ n, hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo ≤
      ENNReal.ofReal (hardShiftJitterBound * (1 + |Real.log (h/c.mass)|) * 6) := by
  unfold hardShiftChartDensity
  refine hardShift_sampling_column_bound (norm_pos_iff.mpr hq) (by positivity)
    (Icc h (2*h)) measurableSet_Icc (fun e => 1 + |Real.log (e/c.mass)|)
    (fun e n => e - ‖q‖ * emissionAngle (hardShiftTriple (e,v) q n) i)
    (fun e he => hardShift_logFactor_slab c hh hc he) ?_ t n₀
  intro e he n
  have h := hardShift_emissionAngle (hardShiftTriple (e,v) q n) i
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg h.1]
  exact (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)).trans_eq (mul_comm _ _)

end QG.Scalar.Scattering
