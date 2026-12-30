import QG.Scalar.Fields.Returns.Closing.RareReturnComplementGraph

/-! First energy graph control of the tiny rotation difference. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral Fields

set_option autoImplicit false

/-- The Hilbert norm pays the spectrum below the cutoff, and the third
energy graph pays its complement. -/
theorem tiny_first_of_norm {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {v : H.E} {L A : ℝ} (hL : 1 ≤ L) (hN : ‖v‖ ≤ A * L^(-3/4 : ℝ))
    (h₃ : E.graphBound 3 v A) : E.graphBound 1 v (3 * A * L^(-1/2 : ℝ)) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := (norm_nonneg _).trans h₃.choose_spec.2
  let R := L^(1/4 : ℝ)
  have hR₁ : 1 ≤ R := Real.one_le_rpow hL (by norm_num)
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  let S := Set.Icc (0 : ℝ) R
  have hS : MeasurableSet S := measurableSet_Icc
  have hLow : E.graphBound 1 (E.P S v) ((1+R) * (A * L^(-3/4 : ℝ))) := by
    have hDom : ∀ᵐ e ∂E.law v,
        ‖(powerSymbol 1 * ind S) e‖ ≤ (1+R) * ‖(1 : ℝ → ℂ) e‖ := by
      filter_upwards [positiveAE hE v] with e he
      by_cases hs : e ∈ S
      · have hCap : e ≤ R := hs.2
        simpa only [Pi.mul_apply, show ind S e = 1 by simp [ind, hs], mul_one, powerSymbol,
          Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (add_nonneg zero_le_one he),
          Pi.one_apply, norm_one] using (add_le_add_right hCap 1)
      · simp only [Pi.mul_apply, show ind S e = 0 by simp [ind, hs], mul_zero, norm_zero,
          Pi.one_apply, norm_one, mul_one]
        positivity
    obtain ⟨y, hy, hyn⟩ := graphOfDomination ((powerMeas 1).mul (indBB hS).1) bbOne.1
      (graphOne E v) (by positivity : 0 ≤ 1+R) hDom
    have hP : Graph (E.mult (ind S)) v (E.P S v) := by
      rw [← boundedInd E hS]
      exact graphBounded E (indBB hS) v
    exact ⟨y, (graphProduct (indBB hS).1 (powerMeas 1) hP).mpr hy,
      hyn.trans (mul_le_mul_of_nonneg_left hN (by positivity))⟩
  obtain ⟨y, hy, hyn⟩ := rareReturn_power_of_low_and_high E hE hR
    (by norm_num : (1 : ℝ) ≤ 3) hLow h₃
  have hRise : R * L^(-3/4 : ℝ) = L^(-1/2 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_add hL₀]
    norm_num
  have hTail : (1+R)^(1-3 : ℝ) ≤ L^(-1/2 : ℝ) := by
    calc
      _ ≤ R^(1-3 : ℝ) := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR₁)
        (le_add_of_nonneg_left zero_le_one) (by norm_num)
      _ = _ := by
        dsimp only [R]
        rw [← Real.rpow_mul hL₀.le]
        norm_num
  refine ⟨y, hy, hyn.trans ?_⟩
  calc
    _ ≤ (2*R) * (A * L^(-3/4 : ℝ)) + L^(-1/2 : ℝ) * A :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right hTail hA)
    _ = (2*A) * (R * L^(-3/4 : ℝ)) + L^(-1/2 : ℝ) * A := by ring
    _ = _ := by rw [hRise]; ring

end QG.Scalar.Dynamics.Einstein
