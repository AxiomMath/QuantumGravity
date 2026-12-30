import QG.Scalar.Dynamics.Einstein.MovingFrames.LowSmall
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInner

/-! Uniformity of the operated comparison from its sequential tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c}

/-- Sequential tests on every admissible annulus and signed date give one
subpower coefficient for all admitted vectors and tests at each large scale. -/
theorem response_operated_uniform (w : Field x) (s : TestsAtMarks)
    (L b : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (hL : Tendsto L atTop atTop)
    (hSeq : ∀ (R t : ℕ → ℝ) (v : ℕ → x.H.E),
      (∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ)) →
      (∀ n, t n ∈ Icc (0 : ℝ) 1) →
      (∀ᶠ n in atTop, ∀ᵐ r ∂x.F.energy.law (v n),
        R n ≤ 1+r ∧ r ≤ 2*R n ∧ r ≤ L n ^ (2/3 : ℝ)) →
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a : x.H.E,
        let F (r : ℝ) := ⟪a, quantumResponse w s (L n) r (v n)⟫_ℂ
        DifferentiableAt ℝ F (b n * t n) ∧ ∃ y : ℂ,
          HasDerivAt (deriv F) y (b n * t n) ∧
          ‖y - iteratedDeriv 2 (fun r => cis (p n r)) (b n * t n) * ⟪a,v n⟫_ℂ‖ ≤
            (L n ^ ε / L n * R n ^ (9/2 : ℝ)) * ‖a‖ * ‖v n‖) :
    ∃ M : ℕ → ℝ, subpower atTop L M 0 ∧
      ∀ᶠ n in atTop, 0 ≤ M n ∧ ResponseOperated w s (L n) (b n) (M n) (p n) := by
  classical
  let P (n : ℕ) (M : ℝ) := ResponseOperated w s (L n) (b n) M (p n)
  let supported (n : ℕ) (R : ℝ) (v : x.H.E) :=
    ∀ᵐ r ∂x.F.energy.law v, R ≤ 1+r ∧ r ≤ 2*R ∧ r ≤ L n ^ (2/3 : ℝ)
  let operated (n : ℕ) (M R t : ℝ) (v a : x.H.E) :=
    let F (r : ℝ) := ⟪a, quantumResponse w s (L n) r v⟫_ℂ
    DifferentiableAt ℝ F (b n * t) ∧ ∃ y : ℂ,
      HasDerivAt (deriv F) y (b n * t) ∧
      ‖y - iteratedDeriv 2 (fun r => cis (p n r)) (b n * t) * ⟪a,v⟫_ℂ‖ ≤
        (M / L n * R ^ (9/2 : ℝ)) * ‖a‖ * ‖v‖
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, P n (L n ^ ε) := by
    have hZero : x.F.energy.law (0 : x.H.E) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact (lawZero _ MeasurableSet.univ 0).mpr (map_zero _)
    have hWitness (n : ℕ) : ∃ (R t : ℝ) (v a : x.H.E),
        (1 ≤ L n → 1 ≤ R ∧ R ≤ L n ^ (2/3 : ℝ)) ∧ t ∈ Icc (0 : ℝ) 1 ∧
        supported n R v ∧ (¬ P n (L n ^ ε) → ¬ operated n (L n ^ ε) R t v a) := by
      by_cases hn : P n (L n ^ ε)
      · refine ⟨1, 0, 0, 0, fun h => ⟨le_rfl, Real.one_le_rpow h (by norm_num)⟩,
          ⟨le_rfl, zero_le_one⟩, ?_, fun h => (h hn).elim⟩
        dsimp only [supported]
        rw [hZero]
        simp
      · simp only [P, ResponseOperated, not_forall] at hn
        obtain ⟨R, hR, hCap, v, hv, a, t, ht, hFail⟩ := hn
        exact ⟨R, t, v, a, fun _ => ⟨hR, hCap⟩, ht, hv, fun _ => hFail⟩
    choose R t v a hRadius hTime hSupport hFail using hWitness
    have hRadius' : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ) :=
      (hL.eventually_ge_atTop 1).mono hRadius
    have hTest := hSeq R t v hRadius' hTime (.of_forall hSupport) ε hε
    filter_upwards [hTest] with n hn
    by_contra hBad
    exact hFail n hBad (hn (a n))
  have hMono : ∀ᶠ n in atTop, ∀ A B, 0 ≤ A → A ≤ B → P n A → P n B := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hLn
    intro A B _ hAB hOp
    change ResponseOperated w s (L n) (b n) B (p n)
    unfold ResponseOperated
    intro R hR hCap v hv a
    dsimp only
    intro t ht
    obtain ⟨hd, y, hy, hN⟩ := hOp R hR hCap v hv a t ht
    refine ⟨hd, y, hy, hN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hAB hLn.le) (Real.rpow_nonneg (zero_le_one.trans hR) _))
      (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨M, hM, hPaid⟩ := QG.Scalar.Dynamics.Radiation.subpower_of_eventual_prices hL P hMono
    (fun ε hε => ⟨1, zero_le_one, by simpa only [one_mul] using hUniform ε hε⟩)
  refine ⟨fun n => |M n|, ?_, hPaid.mono fun n hn => ⟨abs_nonneg _, hn⟩⟩
  intro ε hε
  simpa only [abs_abs] using hM ε hε

end QG.Scalar.Fields
