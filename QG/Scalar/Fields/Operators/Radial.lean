import QG.ScalarModel.Amplitudes
import QG.Boson.DyadicBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The radial square majorant and its exact three-dimensional dilation norm. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel Boson

def radial (k : Space3) : ℝ := (‖k‖ * bracket k ^ 4)⁻¹

def scaledRadial (C L : ℝ) (k : Space3) : ℝ := 4 * C * Real.sqrt L * radial (L • k)

private theorem radial_nonneg (k : Space3) : 0 ≤ radial k := by
  unfold radial
  positivity

private theorem radial_meas : Measurable radial := by
  unfold radial bracket
  fun_prop

private theorem radial_tail_mem : MemLp (fun k : Space3 => ((1 + ‖k‖) ^ 2)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hi := integrable_one_add_norm (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine hi.congr (Eventually.of_forall fun k => ?_)
  simp only [inv_pow, ← pow_mul, Nat.reduceMul,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖), Real.rpow_ofNat]

/-- The singularity at zero is controlled by the compactly supported shell
majorant, and the tail is square integrable. -/
theorem radial_mem : MemLp radial 2 volume := by
  refine ((shellMajorant_mem 0).add (radial_tail_mem.const_mul (4 : ℝ))).mono'
    radial_meas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (radial_nonneg k)]
  change radial k ≤ shellMajorant 0 k + 4 * ((1 + ‖k‖) ^ 2)⁻¹
  by_cases hk : ‖k‖ ≤ 2
  · have hs : shellMajorant 0 k = ‖k‖⁻¹ := by simp [shellMajorant, hk, one_div]
    have hlocal : radial k ≤ ‖k‖⁻¹ := by
      by_cases hz : ‖k‖ = 0
      · simp [radial, hz]
      have hb : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
      exact inv_anti₀ ((norm_nonneg k).lt_of_ne (Ne.symm hz))
        (le_mul_of_one_le_right (norm_nonneg k) (one_le_pow₀ hb))
    rw [hs]
    exact hlocal.trans (le_add_of_nonneg_right (by positivity))
  · have hs : shellMajorant 0 k = 0 := by simp [shellMajorant, hk]
    rw [hs, zero_add]
    have hr : 1 ≤ ‖k‖ := by linarith [lt_of_not_ge hk]
    have hp : 0 < ‖k‖ * bracket k ^ 4 := by
      have hn : 0 < ‖k‖ := by linarith
      unfold bracket
      positivity
    have hb : bracket k ^ 4 = (1 + ‖k‖ ^ 2) ^ 2 := by
      rw [show bracket k ^ 4 = (bracket k ^ 2) ^ 2 by ring, bracket,
        Real.sq_sqrt (by positivity)]
    have hden : (1 + ‖k‖) ^ 2 ≤ 4 * (‖k‖ * bracket k ^ 4) := by
      calc
        _ ≤ (2 * ‖k‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        _ = 4 * ‖k‖ ^ 2 := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [hb]
          calc
            ‖k‖ ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖k‖ ^ 2)]
            _ ≤ ‖k‖ * (1 + ‖k‖ ^ 2) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hr
    have htail : radial k ≤ 4 / (1 + ‖k‖) ^ 2 := by
      rw [radial, ← one_div]
      exact (div_le_div_iff₀ hp (by positivity)).2 (by simpa only [one_mul] using hden)
    exact htail.trans_eq (div_eq_mul_inv _ _)

/-- At positive scale, the square norm scales by the amplitude factor and the
inverse square root of the three-dimensional volume Jacobian. -/
theorem scaledRadial_mem {C L : ℝ} (hC : 0 < C) (hL : 0 < L) :
    MemLp (scaledRadial C L) 2 volume ∧ (∀ k, 0 ≤ scaledRadial C L k) ∧
      Real.sqrt (∫ k, scaledRadial C L k ^ 2) =
        4 * C / L * Real.sqrt (∫ k, radial k ^ 2) := by
  have hcomp : MemLp (fun k : Space3 => radial (L • k)) 2 volume := by
    have hm : AEMeasurable (fun k : Space3 => L • k) volume :=
      (measurable_const_smul L).aemeasurable
    change MemLp (radial ∘ fun k : Space3 => L • k) 2 volume
    apply MemLp.comp_of_map _ hm
    rw [Measure.map_addHaar_smul volume hL.ne']
    exact radial_mem.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hcomp.const_mul _, fun k => mul_nonneg (by positivity) (radial_nonneg _), ?_⟩
  have hpull : (∫ k, scaledRadial C L k ^ 2) =
      (4 * C * Real.sqrt L) ^ 2 * ∫ k, (fun z : Space3 => radial z ^ 2) (L • k) := by
    simp only [scaledRadial, mul_pow, integral_const_mul]
  have hsq : (∫ k, scaledRadial C L k ^ 2) = (4 * C / L) ^ 2 * ∫ k, radial k ^ 2 := by
    rw [hpull, Measure.integral_comp_smul_of_nonneg volume (fun z => radial z ^ 2) L
      (hR := hL.le), finrank_euclideanSpace_fin, smul_eq_mul, mul_pow, Real.sq_sqrt hL.le]
    field_simp [hL.ne']
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end QG.Scalar.Fields
