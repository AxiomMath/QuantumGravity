import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpSlope
import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

noncomputable section

namespace QG.Scalar.Fields

set_option autoImplicit false

open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

theorem flight_frame_chain {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (hOne : ‖(1:E)‖ ≤ 1) {M : ℝ} (hM : 1 ≤ M) (L : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {t : ℝ} {A : ℝ → E},
    DifferentiableAt ℝ A t → ‖A t‖ ≤ M → ‖deriv A t‖ ≤ M →
    ∀ (p : List (ℝ → E)), p.length ≤ L →
    (∀ q ∈ p, DifferentiableAt ℝ q t ∧ ‖q t‖ ≤ M ∧ ‖deriv q t‖ ≤ M) →
    let P := fun s => p.foldr (fun q X => X * NormedSpace.exp (-q s))
      (NormedSpace.exp (-A s))
    DifferentiableAt ℝ P t ∧ ‖P t‖ ≤ C ∧ ‖deriv P t‖ ≤ C := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let B := 1 + Real.exp M + Real.exp (M + 1) * M
  have hSlope₀ : 0 ≤ Real.exp (M + 1) * M := mul_nonneg (Real.exp_nonneg _) hM₀
  have hB : 1 ≤ B :=
    (le_add_of_nonneg_right (Real.exp_nonneg M)).trans (le_add_of_nonneg_right hSlope₀)
  have hExp {t : ℝ} {q : ℝ → E} (hq : DifferentiableAt ℝ q t)
      (hqv : ‖q t‖ ≤ M) (hqd : ‖deriv q t‖ ≤ M) :
      let Q := fun s => NormedSpace.exp (-q s)
      DifferentiableAt ℝ Q t ∧ ‖Q t‖ ≤ B ∧ ‖deriv Q t‖ ≤ B := by
    intro Q
    refine ⟨(NormedSpace.exp_analytic (𝕂 := ℝ) (-q t)).differentiableAt.comp t hq.neg, ?_, ?_⟩
    · calc
        ‖Q t‖ ≤ Real.exp ‖-q t‖ := frameExponential_norm hOne _
        _ ≤ Real.exp M := Real.exp_le_exp.mpr (by simpa only [norm_neg] using hqv)
        _ ≤ B := (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hSlope₀)
    · calc
        ‖deriv Q t‖ ≤ Real.exp (M + 1) * ‖deriv q t‖ :=
          flight_frame_exp_slope hOne hM hq hqv
        _ ≤ Real.exp (M + 1) * M := mul_le_mul_of_nonneg_left hqd (Real.exp_nonneg _)
        _ ≤ B := le_add_of_nonneg_left (add_nonneg zero_le_one (Real.exp_nonneg _))
  induction L with
  | zero =>
      refine ⟨B, hB, ?_⟩
      intro t A hA hAv hAd p hp _
      have hNil : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
      subst p
      exact hExp hA hAv hAd
  | succ L ih =>
      obtain ⟨C, hC, hTail⟩ := ih
      have hC₀ : 0 ≤ C := zero_le_one.trans hC
      have hB₀ : 0 ≤ B := zero_le_one.trans hB
      have hCB : C * B ≤ C * B + C * B := le_add_of_nonneg_right (mul_nonneg hC₀ hB₀)
      have hCC' : C ≤ C * B + C * B := (le_mul_of_one_le_right hC₀ hB).trans hCB
      refine ⟨C * B + C * B, hC.trans hCC', ?_⟩
      intro t A hA hAv hAd p hp hMem
      cases p with
      | nil =>
          obtain ⟨hD, hN, hS⟩ := hTail hA hAv hAd [] (Nat.zero_le L) (by simp)
          exact ⟨hD, hN.trans hCC', hS.trans hCC'⟩
      | cons q qs =>
          obtain ⟨hT, hTv, hTd⟩ := hTail hA hAv hAd qs (Nat.le_of_succ_le_succ hp)
            (fun r hr => hMem r (List.mem_cons_of_mem q hr))
          obtain ⟨hq, hqv, hqd⟩ := hMem q List.mem_cons_self
          obtain ⟨hQ, hQv, hQd⟩ := hExp hq hqv hqd
          let T := fun s => qs.foldr (fun r X => X * NormedSpace.exp (-r s)) (NormedSpace.exp (-A s))
          let Q := fun s => NormedSpace.exp (-q s)
          change DifferentiableAt ℝ (fun s => T s * Q s) t ∧
            ‖T t * Q t‖ ≤ C * B + C * B ∧
            ‖deriv (fun s => T s * Q s) t‖ ≤ C * B + C * B
          have hProd {x y : E} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ B) : ‖x * y‖ ≤ C * B :=
            (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hC₀)
          refine ⟨hT.mul hQ, (hProd hTv hQv).trans hCB, ?_⟩
          rw [deriv_fun_mul hT hQ]
          exact (norm_add_le _ _).trans (add_le_add (hProd hTd hQv) (hProd hTv hQd))

end QG.Scalar.Fields
