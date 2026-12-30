import QG.Scalar.Integration.Operations.DyadicSquareGates
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform jets of the actual dyadic gate in signed native energy coordinates. -/

noncomputable section

open ContinuousLinearMap Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel.BH Fields
open private gateProfile gateProfile_smooth gateProfile_zero_low gateProfile_zero_high dyadicRadius_pos
  from QG.Scalar.Integration.Operations.DyadicSquareGates

set_option autoImplicit false

private theorem normSq_comp_iteratedFDeriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ i ≤ 2, ∀ t, ‖iteratedFDeriv ℝ i f t‖ ≤ C)
    {z : E} (hz : ‖z‖ ≤ 2) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (f ∘ fun y : E => ‖y‖ ^ 2) z‖ ≤ 32 * C := by
  let e (y : E) := ‖y‖ ^ 2
  have he : ContDiff ℝ 2 e := contDiff_id.norm_sq ℝ
  have hd : fderiv ℝ e = fun y => innerSL ℝ y + innerSL ℝ y :=
    funext fun y => by simpa only [two_nsmul] using fderiv_norm_sq_apply y
  have hInner : ‖innerSL ℝ (E := E)‖ ≤ 1 := norm_innerSL_le ℝ
  have hJet (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ‖iteratedFDeriv ℝ i e z‖ ≤ (4 : ℝ) ^ i := by
    have hi₂ := hin.trans hn
    interval_cases i
    · rw [norm_iteratedFDeriv_one, hd]
      have hAt : ‖(innerSL ℝ (E := E)) z‖ ≤ 2 :=
        ((innerSL ℝ (E := E)).le_opNorm z).trans (calc
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hInner (norm_nonneg z)
          _ ≤ 2 := by simpa only [one_mul] using hz)
      exact (norm_add_le _ _).trans (by linarith only [hAt])
    · rw [← norm_iteratedFDeriv_fderiv, hd, norm_iteratedFDeriv_one]
      have hD : fderiv ℝ (fun y : E => innerSL ℝ y + innerSL ℝ y) z =
          innerSL ℝ + innerSL ℝ :=
        (innerSL ℝ (E := E) + innerSL ℝ).fderiv
      rw [hD]
      exact (norm_add_le _ _).trans (by linarith only [hInner])
  have hfac : (n.factorial : ℝ) ≤ 2 := by
    have h := Nat.factorial_le hn
    norm_num at h
    exact_mod_cast h
  have hpow : (4 : ℝ) ^ n ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn).trans (by norm_num)
  refine (norm_iteratedFDeriv_comp_le hf he (by exact_mod_cast hn) z
    (fun i hi => hBound i (hi.trans hn) (e z)) hJet).trans ?_
  calc
    (n.factorial : ℝ) * C * 4 ^ n ≤ (2 * C) * 16 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac hC) hpow (by positivity) (by positivity)
    _ = 32 * C := by ring

/-- All active dyads use the same scalar profiles in native coordinates.
Their signed energy jets through order two share one bound on the ball
of radius two, including the vanishing gates below the floor. -/
theorem lineGate_jets :
    ∃ K ≥ (0 : ℝ), ∀ (floor j : ℕ) (b : ℝ),
      let χ (e : ℝ) := dyadicGate floor j (r j * e)
      let a (e : ℝ) := χ e ^ 2 / 2
      let e (y : SignedFreeNativeEnergy b) := ‖y‖ ^ 2
      ∀ (z : SignedFreeNativeEnergy b), ‖z‖ ≤ 2 → ∀ n ≤ 2,
        ‖iteratedFDeriv ℝ n (fun y => χ (e y) ^ 2) z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ n (deriv a ∘ e) z‖ ≤ K ∧
        ‖iteratedFDeriv ℝ n (iteratedDeriv 2 a ∘ e) z‖ ≤ K := by
  let P (t : ℝ) := gateProfile t ^ 2
  let A (t : ℝ) := P t / 2
  have hP : ContDiff ℝ ∞ P := gateProfile_smooth.pow 2
  have hA : ContDiff ℝ ∞ A := hP.div_const 2
  have hA₁ : ContDiff ℝ ∞ (deriv A) := hA.deriv' (n := ∞)
  have hA₂ : ContDiff ℝ ∞ (iteratedDeriv 2 A) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hA₁.deriv' (n := ∞)
  have hPSupp : HasCompactSupport P := by
    apply (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change P t ≠ 0 at ht
    exact ⟨le_of_not_gt fun h => ht (by simp [P, gateProfile_zero_low h.le]),
      le_of_not_gt fun h => ht (by simp [P, gateProfile_zero_high h.le])⟩
  have hASupp : HasCompactSupport A := hPSupp.mono' (fun t ht => by
    change A t ≠ 0 at ht
    exact subset_closure (show P t ≠ 0 from fun h => ht (by simp [A, h])))
  have hA₂Supp : HasCompactSupport (iteratedDeriv 2 A) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hASupp.deriv.deriv
  obtain ⟨C₀, hC₀, hPrice₀⟩ := hPSupp.exists_bound_iteratedFDeriv hP 2
  obtain ⟨C₁, hC₁, hPrice₁⟩ := hASupp.deriv.exists_bound_iteratedFDeriv hA₁ 2
  obtain ⟨C₂, hC₂, hPrice₂⟩ := hA₂Supp.exists_bound_iteratedFDeriv hA₂ 2
  let K := 32 * (C₀ + C₁ + C₂)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun floor j b => ?_⟩
  intro χ a e z hz n hn
  dsimp only [a]
  by_cases hj : floor ≤ j
  · have hχ : χ = gateProfile := by
      funext t
      simp only [χ, dyadicGate, ite_eq_left hj, mul_div_cancel_left₀ t (dyadicRadius_pos j).ne']
    rw [hχ]
    change ‖iteratedFDeriv ℝ n (P ∘ e) z‖ ≤ K ∧
      ‖iteratedFDeriv ℝ n (deriv A ∘ e) z‖ ≤ K ∧
      ‖iteratedFDeriv ℝ n (iteratedDeriv 2 A ∘ e) z‖ ≤ K
    exact ⟨(normSq_comp_iteratedFDeriv_le (hP.of_le (by simp)) hC₀ hPrice₀ hz hn).trans
        (by dsimp [K]; linarith only [hC₁, hC₂]),
      (normSq_comp_iteratedFDeriv_le (hA₁.of_le (by simp)) hC₁ hPrice₁ hz hn).trans
        (by dsimp [K]; linarith only [hC₀, hC₂]),
      (normSq_comp_iteratedFDeriv_le (hA₂.of_le (by simp)) hC₂ hPrice₂ hz hn).trans
        (by dsimp [K]; linarith only [hC₀, hC₁])⟩
  · have hχ : χ = 0 := by funext t; simp [χ, dyadicGate, hj]
    simp [hχ, Function.comp_def, iteratedFDeriv_fun_zero, hK]

end QG.Scalar.Integration.RegisteredClockBlocks
