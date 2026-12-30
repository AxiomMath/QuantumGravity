import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrobeniusEquation

noncomputable section

namespace QG.Scalar.Barriers

namespace FrobeniusCoefficients

def originCoefficients (C : FrobeniusCoefficients) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    -(C.d0 n * originCoefficients C n +
      (if 1 ≤ n then C.dPrev n * originCoefficients C (n - 1) else 0) +
      (if 2 ≤ n then dPrev2 n * originCoefficients C (n - 2) else 0)) / C.d1 n
termination_by n => n
decreasing_by all_goals omega

def interiorCoefficients (C : FrobeniusCoefficients) (v w : ℂ) : ℕ → ℂ
  | 0 => v
  | 1 => w
  | n + 2 =>
    -(C.d1 n * interiorCoefficients C v w (n + 1) +
      (C.d0 n * interiorCoefficients C v w n +
      (if 1 ≤ n then C.dPrev n * interiorCoefficients C v w (n - 1) else 0) +
      (if 2 ≤ n then dPrev2 n * interiorCoefficients C v w (n - 2) else 0))) / C.d2 n
termination_by n => n
decreasing_by all_goals omega

theorem origin_recurrence (C : FrobeniusCoefficients) (hp0 : C.p0 = 0) (hp1 : 0 < C.p1)
    (hq : C.q0.re = C.p1) : C.recurrence C.originCoefficients := by
  intro n
  have hpos : 0 < ‖C.d1 n‖ := lt_of_lt_of_le (by positivity) (C.norm_d1_origin hq n)
  have hne : C.d1 n ≠ 0 := norm_pos_iff.mp hpos
  have hstep : C.originCoefficients (n + 1) = -C.lowerTerms C.originCoefficients n / C.d1 n := by
    rw [originCoefficients, lowerTerms]
  rw [hstep]
  simp only [d2, hp0, Complex.ofReal_zero, zero_mul, zero_add]
  field_simp
  ring

theorem interior_recurrence (C : FrobeniusCoefficients) (v w : ℂ) (hp0 : 0 < C.p0) :
    C.recurrence (C.interiorCoefficients v w) := by
  intro n
  have hne : C.d2 n ≠ 0 := by
    unfold d2
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 2).ne'
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hp0.ne') hn2) hn1
  have hstep : C.interiorCoefficients v w (n + 2) =
      -(C.d1 n * C.interiorCoefficients v w (n + 1) +
        C.lowerTerms (C.interiorCoefficients v w) n) / C.d2 n := by
    rw [interiorCoefficients, lowerTerms]
  rw [hstep]
  field_simp
  ring

end FrobeniusCoefficients

theorem frobeniusSeries_zero (d : ℕ → ℂ) : frobeniusSeries d 0 = d 0 := by
  unfold frobeniusSeries
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero]

theorem frobenius_taylor_error {d : ℕ → ℂ} {h : ℝ} {N : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) {x : ℂ} (hx : ‖x‖ ≤ h) :
    ‖frobeniusSeries d x - ∑ n ∈ Finset.range (N + 1), d n * x ^ n‖ ≤
      3 * frobeniusEdge d h N ∧
    ‖deriv (frobeniusSeries d) x -
      ∑ n ∈ Finset.range N, frobeniusDerivCoeff d n * x ^ n‖ ≤
      (3 * N + 12) * frobeniusEdge d h N / h := by
  obtain ⟨A, hA, hbound⟩ := frobenius_scaled_bound_all hh hstep
  have ht : 0 < 4 * h / 3 := by positivity
  have hx' : ‖x‖ < 4 * h / 3 := by linarith
  have hb₀ : ∀ n, frobeniusScale d (4 * h / 3) n ≤ A * ((n : ℝ) + (0 : ℕ)) ^ (0 : ℕ) :=
    fun n => by simpa using hbound n
  have hb₁ := frobenius_deriv_bound ht hA hb₀
  have hs₀ := (frobenius_summable ht hb₀ hx').sum_add_tsum_nat_add (N + 1)
  have hs₁ := (frobenius_summable ht hb₁ hx').sum_add_tsum_nat_add N
  have hder := (frobenius_series_derivatives ht hA hbound hx').1.deriv
  have h₀ : frobeniusSeries d x - ∑ n ∈ Finset.range (N + 1), d n * x ^ n =
      ∑' n : ℕ, d (N + 1 + n) * x ^ (N + 1 + n) := by
    unfold frobeniusSeries
    rw [← hs₀, add_sub_cancel_left]
    simp only [add_comm _ (N + 1)]
  have h₁ : deriv (frobeniusSeries d) x -
      ∑ n ∈ Finset.range N, frobeniusDerivCoeff d n * x ^ n =
      ∑' n : ℕ, (↑(N + 1 + n) : ℂ) * d (N + 1 + n) * x ^ (N + n) := by
    rw [hder, frobeniusSeries, ← hs₁, add_sub_cancel_left]
    simp only [frobeniusDerivCoeff]
    congr 1
    funext n
    rw [show n + N = N + n by omega, show N + n + 1 = N + 1 + n by omega]
  rw [h₀, h₁]
  exact (frobenius_taylor_remainders hh hstep hx).2.2

theorem frobenius_origin_coefficients {k a c : ℝ} (hk : 0 < k) :
    let C := frobeniusCoefficients k 0 a c
    C.recurrence C.originCoefficients ∧ C.originCoefficients 0 = 1 := by
  let C := frobeniusCoefficients k 0 a c
  have hp0 : C.p0 = 0 := by simp [C, frobeniusCoefficients]
  have hp1 : 0 < C.p1 := by dsimp [C, frobeniusCoefficients]; positivity
  have hq : C.q0.re = C.p1 := by
    simp [C, frobeniusCoefficients, Complex.mul_re, pow_succ]
  exact ⟨C.origin_recurrence hp0 hp1 hq, by rw [FrobeniusCoefficients.originCoefficients]⟩

theorem frobenius_interior_coefficients {k center a c : ℝ} (hk : 0 < k) (hc : 0 < center)
    (v w : ℂ) :
    let C := frobeniusCoefficients k center a c
    C.recurrence (C.interiorCoefficients v w) ∧
      C.interiorCoefficients v w 0 = v ∧ C.interiorCoefficients v w 1 = w := by
  let C := frobeniusCoefficients k center a c
  have hp0 : 0 < C.p0 := by dsimp [C, frobeniusCoefficients]; positivity
  exact ⟨C.interior_recurrence v w hp0, by rw [FrobeniusCoefficients.interiorCoefficients],
    by rw [FrobeniusCoefficients.interiorCoefficients]⟩

theorem frobenius_series_initial {d : ℕ → ℂ} {h : ℝ} {N : ℕ} (hh : 0 < h)
    (hstep : FrobeniusTailStep d (4 * h / 3) N) :
    frobeniusSeries d 0 = d 0 ∧ deriv (frobeniusSeries d) 0 = d 1 := by
  obtain ⟨A, hA, hb⟩ := frobenius_scaled_bound_all hh hstep
  have ht : 0 < 4 * h / 3 := by positivity
  have hx : ‖(0 : ℂ)‖ < 4 * h / 3 := by simpa using ht
  refine ⟨frobeniusSeries_zero d, ?_⟩
  rw [(frobenius_series_derivatives ht hA hb hx).1.deriv, frobeniusSeries_zero]
  simp [frobeniusDerivCoeff]

end QG.Scalar.Barriers
