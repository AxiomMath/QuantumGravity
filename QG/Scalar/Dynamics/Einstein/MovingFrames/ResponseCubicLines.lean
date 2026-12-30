import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedLines
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubic
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseStoneCubic

/-! Cubic estimates for the linear and quadratic ordinary displacements. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private ordinary_scaled_lines from QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedLines

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {s : ResponseScale}

private theorem ordinary_polynomial_insert {u : ℕ → x.H.E} (hu : ScalePolynomial x.F.energy s u)
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {d : ℕ → Amp} (hd : ScaleLabel s.L d) :
    ∃ v, ScalePolynomial x.F.energy s v ∧
      ∀ᶠ n in atTop, Graph (w.freeΦ (s.L n • d n)).operator (u n) (v n) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨v, hv, hGraph⟩ := hk.ordinary_insert w S hF hd.valid hd.size
  refine ⟨v, hv.polynomial (k := 2+k) ?_, hGraph⟩
  filter_upwards [s.range] with n hn
  change (s.L n * s.R n) * (s.L n)^k ≤ (s.L n)^(2+k)
  have hL := (zero_le_one.trans hn.1).trans hn.2
  rw [pow_add, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.2 hL) (pow_nonneg hL _)

/-- Both ordinary displacement lines have cubic Hilbert-norm remainders
throughout the strength window, including their signed versions. -/
theorem ordinary_cubic_lines (w : Field x) {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    {d : ℕ → Amp} (hd : ScaleLabel s.L d) (a : ℝ) :
    let A := fun n (t : ℝ) => S.displacement ((a*t) • (s.L n • d n))
    let B := fun n (t : ℝ) => S.displacement ((a*t^2) • (s.L n • d n))
    ScaleCubic x.F.energy s A ∧ ScaleCubic x.F.energy s B := by
  intro A B
  let g := fun n => s.L n • d n
  let U := fun n (t : ℝ) => S.displacement (t • g n)
  let c₁ := (a : ℂ) * Complex.I
  let c₂ := ((2*a : ℝ) : ℂ) * Complex.I
  have hStone : ∀ᶠ n in atTop, Stone (w.freeΦ (g n)) (U n) := by
    filter_upwards [hd.valid] with n hn
    have h := w.ordinary _ (line_valid hn.1 (s.L n))
    rw [hF] at h
    exact h
  have hA0 (n : ℕ) (u : x.H.E) : A n 0 u = u := by
    simp only [A, mul_zero, zero_smul, S.displacement_zero]
  have hB0 (n : ℕ) (u : x.H.E) : B n 0 u = u := by
    simp only [B, zero_pow (by decide : 2 ≠ (0 : ℕ)), mul_zero, zero_smul, S.displacement_zero]
  have hZero : ScalePolynomial x.F.energy s (0 : ℕ → x.H.E) :=
    ⟨0, ScaleColumn.zero _ _ (Eventually.of_forall fun _ => by simp)⟩
  have hScalar (b : ℂ) {u : ℕ → x.H.E} (hu : ScalePolynomial x.F.energy s u) :
      ScalePolynomial x.F.energy s (fun n => b • u n) :=
    hu.smul (k := 1) (by simpa only [pow_one] using s.large.eventually_ge_atTop ‖b‖)
  have hExpand {u : ℕ → x.H.E} (hu : ScalePolynomial x.F.energy s u) :
      ∃ d₁ d₂ e₂ : ℕ → x.H.E,
        ScalePolynomial x.F.energy s d₁ ∧ ScalePolynomial x.F.energy s d₂ ∧
        ScalePolynomial x.F.energy s e₂ ∧
        ResponseCubic s (fun n t => A n t (u n)) d₁ d₂ ∧
        ResponseCubic s (fun n t => B n t (u n)) 0 e₂ := by
    obtain ⟨y, hy, hyGraph⟩ := ordinary_polynomial_insert hu w S hF hd
    obtain ⟨z, hz, hzGraph⟩ := ordinary_polynomial_insert hy w S hF hd
    obtain ⟨w₃, hw₃, hwGraph⟩ := ordinary_polynomial_insert hz w S hF hd
    obtain ⟨j, hj⟩ := hz.norm
    obtain ⟨k, hk⟩ := hw₃.norm
    let m := max j k
    have hTime (t : ℝ) : (2*a)*(t^2/2) = a*t^2 := by ring
    have hRemainder : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
        (‖A n t (u n) - u n - t • (c₁ • y n) - (t^2/2 : ℝ) • (c₁^2 • z n)‖ ≤
          (s.L n)^(m+1) * |t|^3) ∧
        (‖B n t (u n) - u n - (t^2/2 : ℝ) • (c₂ • y n)‖ ≤
          (s.L n)^(m+1) * |t|^3) := by
      filter_upwards [hStone, hyGraph, hzGraph, hwGraph, hj, hk, s.large.eventually_ge_atTop 1,
        s.large.eventually_ge_atTop (|a|^3), s.large.eventually_ge_atTop (|2*a|^2)]
        with n hStone hy hz hw hZ hW hL hA hB
      intro t ht
      have ht₁ := ht.trans (inv_le_one_of_one_le₀ hL)
      have hPrice {b e : ℝ} (hb : b ≤ s.L n) (he : e ≤ (s.L n)^m) (he₀ : 0 ≤ e) :
          b*e*|t|^3 ≤ (s.L n)^(m+1)*|t|^3 := by
        rw [pow_succ' (s.L n) m]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hb he he₀ (zero_le_one.trans hL)) (pow_nonneg (abs_nonneg _) _)
      have hLin := (response_stone_lines_cubic hStone hy hz hw a ht₁).1
      have hQuad := (response_stone_lines_cubic hStone hy hz hw (2*a) ht₁).2
      refine ⟨?_, ?_⟩
      · have hBudget := hPrice hA (hW.trans (pow_le_pow_right₀ hL (le_max_right j k)))
          (norm_nonneg _)
        exact (show ‖A n t (u n) - u n - t • (c₁ • y n) - (t^2/2 : ℝ) • (c₁^2 • z n)‖ ≤
          |a|^3 * ‖w₃ n‖ * |t|^3 from hLin).trans hBudget
      · have hBudget := hPrice hB (hZ.trans (pow_le_pow_right₀ hL (le_max_left j k)))
          (norm_nonneg _)
        exact (show ‖B n t (u n) - u n - (t^2/2 : ℝ) • (c₂ • y n)‖ ≤
          |2*a|^2 * ‖z n‖ * |t|^3 by simpa only [U, hTime] using hQuad).trans hBudget
    refine ⟨_, _, _, hScalar c₁ hy, hScalar (c₁^2) hz, hScalar c₂ hy, ⟨m+1, ?_⟩, ⟨m+1, ?_⟩⟩
    · exact hRemainder.mono fun _ h t ht => by simpa only [hA0] using (h t ht).1
    · exact hRemainder.mono fun _ h t ht => by
        simpa only [hB0, Pi.zero_apply, smul_zero, sub_zero] using (h t ht).2
  obtain ⟨hA, hB⟩ := ordinary_scaled_lines w hF hd a
  refine ⟨⟨hA.strong.mono fun _ h => h.1, ?_⟩, ⟨hB.strong.mono fun _ h => h.1, ?_⟩⟩
  · intro u hu
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h, _⟩ := hExpand hu
    exact ⟨d₁, d₂, by simpa only [hA0] using hu, hd₁, hd₂, h⟩
  · intro u hu
    obtain ⟨_, _, e₂, _, _, he₂, _, h⟩ := hExpand hu
    exact ⟨0, e₂, by simpa only [hB0] using hu, hZero, he₂, h⟩

end QG.Scalar.Fields
