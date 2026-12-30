import QG.Scalar.Laboratory.Communication.Probes.CenterCoordinates
import QG.ScalarModel.ResolvedStress
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Logarithmic bounds for centre derivatives under finite profile transitions. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)
open ScalarModel.Lab (Smoothing)

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem center_log_sum {ι α : Type} [Fintype ι]
    (a C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (w L : α → ℝ) (hw : ∀ t, 0 ≤ w t) (hL : ∀ t, 1 ≤ L t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t,
      (∑ i, a i * (C i * (L t) ^ C i * w t)) ≤ B * (L t) ^ B * w t := by
  let D (i : ι) := max (a i * C i) (C i)
  let B := ∑ i, D i
  have hD (i : ι) : 0 ≤ D i := (hC i).trans (le_max_right _ _)
  refine ⟨B, Finset.sum_nonneg (fun i _ => hD i), fun t => ?_⟩
  calc
    (∑ i, a i * (C i * (L t) ^ C i * w t)) ≤ ∑ i, D i * (L t) ^ B * w t := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hCB : C i ≤ B := (le_max_right (a i * C i) _).trans
        (Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i))
      have hPow := Real.rpow_le_rpow_of_exponent_le (hL t) hCB
      calc
        _ = (a i * C i) * (L t) ^ C i * w t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left (a i * C i) _) hPow
            (Real.rpow_nonneg (zero_le_one.trans (hL t)) _) (hD i)) (hw t)
    _ = _ := by simp only [← Finset.sum_mul, B]

/-- Each additional centre derivative costs one inverse length, with an
updated logarithmic price from the finitely many profiles in the transition. -/
theorem center_log_prices {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Smoothing → α → Space3 → E) (δ w L : α → ℝ)
    (hδ : ∀ t, 0 < δ t) (hw : ∀ t, 0 ≤ w t) (hL : ∀ t, 1 ≤ L t)
    (hf : ∀ R t, ContDiff ℝ ∞ (F R t))
    (price : ∀ R, ∃ C : ℝ, 0 ≤ C ∧ ∀ t r, ‖F R t r‖ ≤ C * (L t) ^ C * w t)
    (hD : ∀ R (e : Space3), ∃ (a : Fin 8 → ℝ) (P : Fin 8 → Smoothing),
      ∀ t r, δ t • fderiv ℝ (F R t) r e = ∑ k, a k • F (P k) t r)
    (m : ℕ) (R : Smoothing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r, δ t ^ m * ‖iteratedFDeriv ℝ m (F R t) r‖ ≤ C * (L t) ^ C * w t := by
  induction m generalizing R with
  | zero =>
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using price R
  | succ m ih =>
    have hDirection (e : Space3) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t r,
          δ t ^ (m + 1) * ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ (F R t) y e) r‖ ≤ C * (L t) ^ C * w t := by
      obtain ⟨a, P, hTransition⟩ := hD R e
      choose C hC hOrder using fun k => ih (P k)
      obtain ⟨B, hB, hPrice⟩ := center_log_sum (fun k => ‖a k‖) C hC w L hw hL
      refine ⟨B, hB, ?_⟩
      intro t r
      let D := fun y => fderiv ℝ (F R t) y e
      have hSmooth : ContDiff ℝ m D :=
        ((hf R t).fderiv_right (by simp)).clm_apply contDiff_const
      have hSmoothProfile (k : Fin 8) : ContDiff ℝ m (F (P k) t) :=
        (hf (P k) t).of_le (by simp)
      have hDerivative :
          δ t • iteratedFDeriv ℝ m D r = ∑ k, a k • iteratedFDeriv ℝ m (F (P k) t) r := calc
        _ = iteratedFDeriv ℝ m (fun y => δ t • D y) r :=
          (iteratedFDeriv_const_smul_apply' hSmooth.contDiffAt).symm
        _ = iteratedFDeriv ℝ m (fun y => ∑ k, a k • F (P k) t y) r := by
          rw [show (fun y => δ t • D y) = _ from funext (hTransition t)]
        _ = _ := by
          rw [iteratedFDeriv_fun_sum_apply
            (fun k _ => ((hSmoothProfile k).const_smul (a k)).contDiffAt)]
          exact Finset.sum_congr rfl fun k _ =>
            iteratedFDeriv_const_smul_apply' (hSmoothProfile k).contDiffAt
      calc
        δ t ^ (m + 1) * ‖iteratedFDeriv ℝ m D r‖ = δ t ^ m * ‖δ t • iteratedFDeriv ℝ m D r‖ := by
          rw [pow_succ, norm_smul, Real.norm_of_nonneg (hδ t).le, mul_assoc]
        _ = δ t ^ m * ‖∑ k, a k • iteratedFDeriv ℝ m (F (P k) t) r‖ := by rw [hDerivative]
        _ ≤ δ t ^ m * ∑ k, ‖a k • iteratedFDeriv ℝ m (F (P k) t) r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (hδ t).le _)
        _ ≤ ∑ k, ‖a k‖ * (C k * (L t) ^ C k * w t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, mul_left_comm (δ t ^ m)]
          exact mul_le_mul_of_nonneg_left (hOrder k t r) (norm_nonneg _)
        _ ≤ _ := hPrice t
    choose C hC hDirectionBound using fun i : Fin 3 => hDirection (EuclideanSpace.single i 1)
    obtain ⟨B, hB, hPrice⟩ := center_log_sum (fun _ => 1) C hC w L hw hL
    refine ⟨B, hB, ?_⟩
    intro t r
    calc
      _ ≤ δ t ^ (m + 1) *
          ∑ i : Fin 3, ‖iteratedFDeriv ℝ m
            (fun y => fderiv ℝ (F R t) y (EuclideanSpace.single i 1)) r‖ :=
        mul_le_mul_of_nonneg_left (center_coordinates (F R t) (hf R t) m r) (pow_nonneg (hδ t).le _)
      _ ≤ ∑ i : Fin 3, C i * (L t) ^ C i * w t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hDirectionBound i t r
      _ ≤ _ := by simpa only [one_mul] using hPrice t

end QG.Scalar.Measurements.Laboratory
