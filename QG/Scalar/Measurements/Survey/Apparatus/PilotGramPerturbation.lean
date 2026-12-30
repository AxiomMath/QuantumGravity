import QG.Scalar.Measurements.Survey.Apparatus.PilotSeparatedSynthesis
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Frobenius (L²) Gram perturbation for a collection of Cartesian components. -/

noncomputable section

open MeasureTheory WithLp
open scoped BigOperators ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

variable {X I A : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I] [Fintype A]

def frozenFourierSynthesis (e : I → Lp ℂ 2 μ) (c : I → ℂ) (s : I → A → ℂ) :
    PiLp 2 (fun _ : A => Lp ℂ 2 μ) :=
  toLp 2 fun a => ∑ i, (c i * s i a) • e i

theorem frozenFourierSynthesis_norm_sq (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (c : I → ℂ) (s : I → A → ℂ) :
    ‖frozenFourierSynthesis e c s‖ ^ 2 =
      ∑ i, ‖c i‖ ^ 2 * (∑ a, ‖s i a‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a, ‖∑ i, (c i * s i a) • e i‖ ^ 2) = _
  simp_rw [fourierSum_norm_sq e he, norm_mul, mul_pow]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem frozenFourierSynthesis_lower (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (c : I → ℂ) (s : I → A → ℂ) {g : ℝ} (_hg : 0 ≤ g)
    (hs : ∀ i, g ^ 2 ≤ ∑ a, ‖s i a‖ ^ 2) :
    g * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖frozenFourierSynthesis e c s‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
  rw [frozenFourierSynthesis_norm_sq e he, mul_pow, Real.sq_sqrt (by positivity),
    mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (by positivity)

theorem lowerGram_of_fourierPerturbation (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (c : I → ℂ) (s : I → A → ℂ) (u : PiLp 2 (fun _ : A => Lp ℂ 2 μ))
    {g E : ℝ} (hg : 0 ≤ g) (hE : 0 ≤ E) (hs : ∀ i, g ^ 2 ≤ ∑ a, ‖s i a‖ ^ 2)
    (err : ∀ a, ‖u a - (frozenFourierSynthesis e c s) a‖ ≤ E * Real.sqrt (∑ i, ‖c i‖ ^ 2)) :
    (g - Real.sqrt (Fintype.card A) * E) * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖u‖ := by
  have hErr : ‖u - frozenFourierSynthesis e c s‖ ≤
      Real.sqrt (Fintype.card A) * E * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
    change (∑ a, ‖u a - (frozenFourierSynthesis e c s) a‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ _ : A, (E * Real.sqrt (∑ i, ‖c i‖ ^ 2)) ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (err a) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hTri' : ‖frozenFourierSynthesis e c s‖ ≤ ‖u‖ + ‖u - frozenFourierSynthesis e c s‖ := by
    simpa only [sub_sub_cancel, add_comm] using norm_sub_le u (u - frozenFourierSynthesis e c s)
  rw [sub_mul]
  linarith [frozenFourierSynthesis_lower e he c s hg hs]


end QG.Scalar.Laboratory.NativePilotAdmission
