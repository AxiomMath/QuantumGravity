import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields

/-! A localized amplitude and its energy and inverse-energy representatives. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (weighted_amplitude_of_X)

open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private norm_indicator_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields

set_option autoImplicit false

theorem flight_grazing_band (c : Constants) {f : Amp} (hf : Amplitude f)
    {ξ : Space3} {d ε : ℝ} (hd : 0 < d) (hξ : 2*d ≤ ‖ξ‖) (hε : 0 ≤ ε)
    (h : ∀ a, (∫ k in {k : Space3 | d ≤ ‖k-ξ‖}, ‖f k a‖^2) ≤ ε^2) :
    let u := (Metric.ball ξ d).indicator f
    let r := Real.sqrt (c.hbar * ‖ξ‖)
    Amplitude u ∧ Amplitude (toAmp c u) ∧ Amplitude (toEnergy c u) ∧
    pairAmp u (realMate u) = 0 ∧ normAmp u ≤ normAmp f ∧
    normAmp (f-u) ≤ Real.sqrt (Fintype.card Component) * ε ∧
    normAmp (toEnergy c u) ≤ 2*r*normAmp u ∧
    normAmp (r • toAmp c u - u) ≤ (2*d/‖ξ‖)*normAmp u := by
  intro u r
  let S := Metric.ball ξ d
  let q (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hS : MeasurableSet S := measurableSet_ball
  have hdist (k : Space3) (hk : k ∈ S) : ‖k - ξ‖ < d := by
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hk
  have hdiff (k : Space3) (hk : k ∈ S) : |‖k‖ - ‖ξ‖| < d :=
    (abs_norm_sub_norm_le k ξ).trans_lt (hdist k hk)
  have hξpos : 0 < ‖ξ‖ := by linarith
  have hfreq (k : Space3) (hk : k ∈ S) : ‖ξ‖ / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * ‖ξ‖ := by
    have hclose := abs_lt.mp (hdiff k hk)
    constructor <;> linarith
  have hoff (k : Space3) (hk : k ∉ S) : u k = 0 := indicator_of_notMem hk f
  have hpair : pairAmp u (realMate u) = 0 := by
    apply QG.Scalar.Laboratory.PilotGrazingFrozenSymbol.grazing_reflected_pair_zero u _ hoff
    apply Set.disjoint_left.mpr
    intro k hk hn
    change -k ∈ S at hn
    have hadd : ‖(k - ξ) + (-k - ξ)‖ = 2 * ‖ξ‖ := by
      rw [show (k - ξ) + (-k - ξ) = -(ξ + ξ) by abel,
        norm_neg, ← two_smul ℝ ξ, norm_smul]
      norm_num
    have htriangle := norm_add_le (k - ξ) (-k - ξ)
    rw [hadd] at htriangle
    linarith [hdist k hk, hdist (-k) hn]
  have hWeight {a : Amp} (ha : Amplitude a) {w : Space3 → ℝ} {B : ℝ}
      (hm : Measurable w) (hb : ∀ k, |w k| ≤ B) :
      Amplitude (weightedAmp a w) ∧ normAmp (weightedAmp a w) ≤ B * normAmp a := by
    have hX : X 0 a := by simpa only [X, xWeight_zero_eq] using ha
    simpa only [xNorm_zero_eq_normAmp] using
      weighted_amplitude_of_X hX hm (fun k => by simpa only [pow_zero, mul_one] using hb k)
  have hcut : weightedAmp f (S.indicator fun _ => (1 : ℝ)) = u := by
    funext k
    change S.indicator (fun _ => (1 : ℝ)) k • f k = S.indicator f k
    by_cases hk : k ∈ S <;> simp [hk]
  have hcutBound (k : Space3) : |S.indicator (fun _ => (1 : ℝ)) k| ≤ 1 := by
    by_cases hk : k ∈ S <;> simp [hk]
  have hlocal : Amplitude u ∧ normAmp u ≤ normAmp f := by
    simpa only [hcut, one_mul] using
      hWeight hf (measurable_const.indicator hS) hcutBound
  have hWeightOn {w : Space3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hm : Measurable w)
      (hb : ∀ k ∈ S, |w k| ≤ B) :
      Amplitude (weightedAmp u w) ∧ normAmp (weightedAmp u w) ≤ B * normAmp u := by
    have he : weightedAmp u (S.indicator w) = weightedAmp u w := by
      funext k
      change S.indicator w k • u k = w k • u k
      by_cases hk : k ∈ S
      · rw [indicator_of_mem hk]
      · rw [hoff k hk, smul_zero, smul_zero]
    rw [← he]
    apply hWeight hlocal.1 (hm.indicator hS)
    intro k
    by_cases hk : k ∈ S
    · simpa only [indicator_of_mem hk] using hb k hk
    · simpa only [indicator_of_notMem hk, abs_zero] using hB
  have htail : normAmp (f-u) ≤ Real.sqrt (Fintype.card Component) * ε := by
    have he : f - u = Sᶜ.indicator f := by
      funext k
      change f k - S.indicator f k = Sᶜ.indicator f k
      by_cases hk : k ∈ S <;> simp [hk]
    have hregion : Sᶜ = {k : Space3 | d ≤ ‖k-ξ‖} := by
      ext k
      simp only [S, mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, mem_ofPred_eq]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [he, norm_indicator_sq hS.compl hf, mul_pow, Real.sq_sqrt (by positivity)]
    change (∫ k in Sᶜ, ∑ a : Component, ‖f k a‖ ^ 2) ≤ _
    rw [integral_finsetSum]
    · calc
        _ ≤ ∑ _a : Component, ε ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [hregion]
          exact h a
        _ = _ := by simp
    · intro a _
      exact ((hf.1 a).integrable_norm_pow (by decide : 2 ≠ 0)).restrict
  have hqMeas : Measurable q := by dsimp only [q]; fun_prop
  have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r ^ 2 = c.hbar * ‖ξ‖ := Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))
  have hqSq (k : Space3) : q k ^ 2 = c.hbar * ‖k‖ :=
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))
  have hqLowerPos : 0 < Real.sqrt (c.hbar * (‖ξ‖ / 2)) :=
    Real.sqrt_pos.mpr (mul_pos c.quantum (by positivity))
  have hqLower (k : Space3) (hk : k ∈ S) : Real.sqrt (c.hbar * (‖ξ‖ / 2)) ≤ q k :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hfreq k hk).1 c.quantum.le)
  have hamp : Amplitude (toAmp c u) := by
    refine (hWeightOn (inv_nonneg.mpr hqLowerPos.le) hqMeas.inv ?_).1
    intro k hk
    change |(q k)⁻¹| ≤ _
    rw [abs_of_nonneg (inv_nonneg.mpr (hqLowerPos.trans_le (hqLower k hk)).le)]
    exact inv_le_inv₀ (hqLowerPos.trans_le (hqLower k hk)) hqLowerPos |>.mpr (hqLower k hk)
  have henergy : Amplitude (toEnergy c u) ∧ normAmp (toEnergy c u) ≤ 2*r*normAmp u := by
    refine hWeightOn (by positivity) hqMeas fun k hk => ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    have hb := mul_le_mul_of_nonneg_left (hfreq k hk).2 c.quantum.le
    rw [hqSq k, mul_pow, hrSq]
    nlinarith [mul_nonneg c.quantum.le hξpos.le]
  refine ⟨hlocal.1, hamp, henergy.1, hpair, hlocal.2, htail, henergy.2, ?_⟩
  let w (k : Space3) := r * (q k)⁻¹ - 1
  have hwMeas : Measurable w :=
    (measurable_const.mul hqMeas.inv).sub measurable_const
  have hweighted : r • toAmp c u - u = weightedAmp u w := by
    funext k
    change r • ((q k)⁻¹ • u k) - u k = w k • u k
    dsimp only [w]
    rw [smul_smul, sub_smul, one_smul]
  rw [hweighted]
  refine (hWeightOn (by positivity) hwMeas fun k hk => ?_).2
  have hqpos : 0 < q k := hqLowerPos.trans_le (hqLower k hk)
  have hsumpos : 0 < r + q k := add_pos_of_nonneg_of_pos hrnonneg hqpos
  have hgap : |r - q k| * (r + q k) ≤ c.hbar * d := by
    rw [← abs_of_pos hsumpos, ← abs_mul, show (r - q k) * (r + q k) = r^2 - q k^2 by ring,
      hrSq, hqSq k, ← mul_sub, abs_mul, abs_of_pos c.quantum, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hdiff k hk).le c.quantum.le
  have hdenom : c.hbar * ‖ξ‖ ≤ 2 * q k * (r + q k) := by
    calc
      _ ≤ 2 * q k ^ 2 := by
        rw [hqSq k]
        have hb := mul_le_mul_of_nonneg_left (hfreq k hk).1 c.quantum.le
        linarith
      _ ≤ _ := by nlinarith [mul_nonneg hqpos.le hrnonneg]
  dsimp only [w]
  rw [← div_eq_mul_inv, div_sub_one hqpos.ne', abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  apply le_of_mul_le_mul_right _ hsumpos
  calc
    _ ≤ c.hbar * d := hgap
    _ = d / ‖ξ‖ * (c.hbar * ‖ξ‖) := by field_simp
    _ ≤ d / ‖ξ‖ * (2 * q k * (r + q k)) :=
      mul_le_mul_of_nonneg_left hdenom (div_nonneg hd.le hξpos.le)
    _ = _ := by ring

end QG.Scalar.Fields
