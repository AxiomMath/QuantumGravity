import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenInfrared

/-! The incident annular probe belongs to the smooth energy core with an upper-cut bound. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_incident_test (c : Constants) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ R > (0:ℝ), ∀ y : Amp, Amplitude y →
      (∃ a > (0:ℝ), ∀ᵐ k ∂volume, y k ≠ 0 → a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R) →
      let f := weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) y
      let u := toEnergy c f
      Amplitude f ∧ Geometry.AmpCore c u ∧ toAmp c u =ᵐ[volume] f ∧
        xNorm j u ≤ K * (1+R)^(j+1) * normAmp y := by
  let C : ℝ := max 1 c.hbar⁻¹
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * C ^ j, mul_pos (by norm_num) (pow_pos hC _), ?_⟩
  intro R hR y hy hAnn f u
  obtain ⟨a, ha, hSupp⟩ := hAnn
  let energy (k : Space3) := c.hbar * ‖k‖
  let root (k : Space3) := Real.sqrt (energy k)
  let S : Set Space3 := {k | a ≤ ‖k‖ ∧ energy k ≤ R}
  have hEnergy : Measurable energy := measurable_const.mul continuous_norm.measurable
  have hRoot : Measurable root := Real.continuous_sqrt.measurable.comp hEnergy
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le hEnergy measurable_const)
  have hWeight {w : Space3 → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B)
      (hBound : ∀ k ∈ S, |w k| ≤ B) :
      Amplitude (weightAmp w y) ∧ normAmp (weightAmp w y) ≤ B * normAmp y := by
    have hIndicator : ∀ᵐ k ∂volume, |S.indicator w k| ≤ B := by
      refine ae_of_all _ fun k => ?_
      by_cases hk : k ∈ S
      · simpa only [indicator_of_mem hk] using hBound k hk
      · simpa only [indicator_of_notMem hk, abs_zero] using hB
    have hEq : weightAmp (S.indicator w) y =ᵐ[volume] weightAmp w y := by
      filter_upwards [hSupp] with k hk
      by_cases hMem : k ∈ S
      · simp only [weightAmp, indicator_of_mem hMem]
      · have hz : y k = 0 := by
          by_contra hne
          exact hMem (hk hne)
        simp [weightAmp, hz]
    obtain ⟨hAmp, hNorm⟩ :=
      QG.Scalar.Laboratory.faceGreen_bounded_weight (hw.indicator hS) hB hIndicator hy
    exact ⟨amplitude_congr hEq hAmp, (norm_congr hEq).symm.trans_le hNorm⟩
  have hf : Amplitude f := by
    let B : ℝ := 1 + (Real.sqrt (c.hbar * a))⁻¹
    have hBound (k : Space3) (hk : k ∈ S) : |1 + (root k)⁻¹| ≤ B := by
      rw [abs_of_nonneg (by dsimp [root]; positivity)]
      exact add_le_add_right (inv_anti₀ (Real.sqrt_pos.2 (mul_pos c.quantum ha))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk.1 c.quantum.le))) 1
    exact (hWeight (measurable_const.add hRoot.inv) (by dsimp [B]; positivity) hBound).1
  have hBracket (k : Space3) (hk : k ∈ S) : bracket k ≤ C * (1 + R) := by
    have hRadial : ‖k‖ ≤ c.hbar⁻¹ * R := by
      have h := mul_le_mul_of_nonneg_left hk.2 (inv_pos.mpr c.quantum).le
      change c.hbar⁻¹ * (c.hbar * ‖k‖) ≤ c.hbar⁻¹ * R at h
      rwa [← mul_assoc, inv_mul_cancel₀ c.quantum.ne', one_mul] at h
    calc
      bracket k ≤ 1 + ‖k‖ := by
        unfold bracket
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
      _ ≤ C + C * R := add_le_add (le_max_left _ _)
        (hRadial.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le))
      _ = C * (1 + R) := by ring
  have hEnergyBound (m : ℕ) : X m u ∧ xNorm m u ≤
      (2 * C ^ m * (1 + R)^(m + 1)) * normAmp y := by
    let w (k : Space3) := bracket k ^ m * (root k + 1)
    have hMeasBracket : Measurable bracket := by unfold bracket; fun_prop
    have hw : Measurable w := (hMeasBracket.pow_const m).mul (hRoot.add_const 1)
    have hDom (k : Space3) (hk : k ∈ S) : |w k| ≤ 2 * C ^ m * (1 + R)^(m + 1) := by
      have hSqrt : root k ≤ Real.sqrt R := Real.sqrt_le_sqrt hk.2
      have hSqrtR : Real.sqrt R ≤ 1 + R :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg R]⟩
      have hRootBound : root k + 1 ≤ 2 + R := by linarith only [hSqrt, hSqrtR]
      rw [abs_of_nonneg (by dsimp [w, bracket, root]; positivity)]
      calc
        w k ≤ (C * (1 + R))^m * (2 * (1 + R)) :=
          mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hBracket k hk) m)
            (by linarith only [hRootBound, hR]) (by dsimp [root]; positivity) (by positivity)
        _ = 2 * C ^ m * (1 + R)^(m + 1) := by rw [mul_pow, pow_succ]; ring
    have hEq : xWeight m u =ᵐ[volume] weightAmp w y := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      have hPos : 0 < root k := Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))
      have hScalar : root k * (1 + (root k)⁻¹) = root k + 1 := by
        rw [mul_add, mul_one, mul_inv_cancel₀ hPos.ne']
      change ((bracket k ^ m : ℝ) : ℂ) • ((root k : ℂ) •
        (((1 + (root k)⁻¹ : ℝ) : ℂ) • y k)) = (w k : ℂ) • y k
      simp only [w, smul_smul, ← Complex.ofReal_mul, hScalar]
    obtain ⟨hAmp, hNorm⟩ := hWeight hw (by positivity) hDom
    exact ⟨amplitude_congr hEq.symm hAmp, (norm_congr hEq).trans_le hNorm⟩
  have hRound : toAmp c u =ᵐ[volume] f := toAmp_toEnergy c f
  exact ⟨hf, ⟨fun m => (hEnergyBound m).1, amplitude_congr hRound.symm hf⟩, hRound,
    (hEnergyBound j).2⟩

end QG.Scalar.Fields
