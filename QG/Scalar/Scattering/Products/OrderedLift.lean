import QG.Scalar.Scattering.Products.OrderedBlock
import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Products.OrderedPowerTail

/-! Input-indexed coherent expansions of a single normal operator. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {H : Hilbert} (S : Sectors H)

/-- Place the `k`-spectator block at input occupation `s+k`. -/
def orderedLift (r s : ℕ) (M : Op H) (n : ℕ) : Op H :=
  if s ≤ n then orderedBlock S r s M (n-s) else 0

/-- Summing the common spectator powers gives the coherent exponential
factor while the active kernel acts on the fixed powers `r` and `s`. -/
theorem orderedLift_expansion {r : ℕ} (hr : r ≤ 2) (s : ℕ) (M : Op H) :
    OrderedExpansion S (orderedLift S r s M)
      (fun u v => ⟪orderedPower S r u, M (orderedPower S s v)⟫_ℂ) := by
  constructor
  · intro n v
    by_cases h : s ≤ n
    · have hn : s + (n-s) = n := by omega
      simpa only [orderedLift, ite_eq_left h, hn] using
        orderedBlock_input S r s M (n-s) v
    · simp only [orderedLift, ite_eq_right h, zero_apply]
  · intro n v
    by_cases h : s ≤ n
    · rw [orderedLift, ite_eq_left h]
      exact orderedLow_of_count S (show r + (n-s) ≤ n+2 by omega)
        (orderedBlock_output S r s M (n-s) v)
    · rw [orderedLift, ite_eq_right h, zero_apply]
      exact Submodule.zero_mem _
  · intro v
    let Y (k : ℕ) := orderedBlock S r s M k (S.expVec (configuration v))
    have hSum : Summable Y :=
      ((orderedPower_summable S r v).mul_left ‖M (orderedPower S s v)‖).of_norm_bounded
        (fun k => orderedBlock_bound S r s M k v)
    let y := ∑' k, Y k
    have hy : HasSum Y y := hSum.hasSum
    refine ⟨y, ?_, fun u => ?_⟩
    · have hShift := ordered_shift_sum (H := H) s (y := Y) (u := y) 1 (by
        simpa only [Complex.ofReal_one, one_pow, one_smul] using hy)
      refine hShift.congr_fun fun n => ?_
      by_cases hn : s ≤ n
      · simp only [orderedLift, Y, ite_eq_left hn, Complex.ofReal_one, one_pow, one_smul]
      · simp only [orderedLift, ite_eq_right hn, zero_apply, smul_zero]
    · have hExp : HasSum (fun k : ℕ => (⟪u, v⟫_ℝ : ℂ) ^ k / k.factorial)
          (Complex.exp (⟪u, v⟫_ℝ : ℂ)) := by
        simpa only [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (⟪u, v⟫_ℝ : ℂ)
      apply (hy.mapL (innerSL ℂ (S.expVec (configuration u)))).unique
      refine (hExp.mul_left _).congr_fun fun k => ?_
      change ⟪S.expVec (configuration u),
        orderedBlock S r s M k (S.expVec (configuration v))⟫_ℂ = _
      rw [orderedBlock_pair, orderedPower_inner]

end QG.Scalar.Scattering
