import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrobeniusSeries

noncomputable section

namespace QG.Scalar.Barriers

namespace FrobeniusCoefficients

open Complex

def P (C : FrobeniusCoefficients) (x : ℂ) : ℂ :=
  C.p0 + C.p1 * x + C.p2 * x ^ 2 + x ^ 3

def Q (C : FrobeniusCoefficients) (x : ℂ) : ℂ :=
  C.q0 + C.q1 * x + C.q2 * x ^ 2 + 2 * I * x ^ 3

def U (C : FrobeniusCoefficients) (x : ℂ) : ℂ := C.u0 + C.angular * x

private def shift (q : ℕ) (e : ℕ → ℂ) (n : ℕ) : ℂ :=
  if q ≤ n then e (n - q) else 0

private theorem hasSum_shift {x : ℂ} {e : ℕ → ℂ} {v : ℂ}
    (h : HasSum (fun n : ℕ => e n * x ^ n) v) (q : ℕ) (b : ℂ) :
    HasSum (fun n => (b * shift q e n) * x ^ n) (b * x ^ q * v) := by
  have hz : (∑ n ∈ Finset.range q, (b * shift q e n) * x ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [shift, Nat.not_le_of_lt (Finset.mem_range.mp hn)]
  have he : (fun n => (b * shift q e (n + q)) * x ^ (n + q)) =
      fun n => (b * x ^ q) * (e n * x ^ n) := by
    funext n
    simp only [shift, show q ≤ n + q by omega, ite_true, show n + q - q = n by omega, pow_add]
    ring
  have hs : HasSum (fun n => (b * shift q e (n + q)) * x ^ (n + q)) (b * x ^ q * v) := by
    rw [he]
    exact h.mul_left _
  have hsum := (hasSum_nat_add_iff (f := fun n => (b * shift q e n) * x ^ n) q).mp hs
  rw [hz, add_zero] at hsum
  exact hsum

private theorem coefficient_identity (C : FrobeniusCoefficients) (d : ℕ → ℂ) (n : ℕ) :
    let e := frobeniusDerivCoeff d
    let e' := frobeniusDerivCoeff e
    ((C.p0 : ℂ) * shift 0 e' n + C.p1 * shift 1 e' n + C.p2 * shift 2 e' n +
      1 * shift 3 e' n) +
      (C.q0 * shift 0 e n + C.q1 * shift 1 e n + C.q2 * shift 2 e n +
        (2 * I) * shift 3 e n) -
      ((C.u0 : ℂ) * shift 0 d n + C.angular * shift 1 d n) =
    C.d2 n * d (n + 2) + C.d1 n * d (n + 1) + C.lowerTerms d n := by
  rcases n with _ | _ | _ | n
  · simp [shift, frobeniusDerivCoeff, d2, d1, lowerTerms, d0]
    ring
  · simp [shift, frobeniusDerivCoeff, d2, d1, lowerTerms, d0, dPrev]
    ring
  · simp [shift, frobeniusDerivCoeff, d2, d1, lowerTerms, d0, dPrev, dPrev2]
    ring
  · have h₁ : 1 ≤ n + 1 + 1 + 1 := by omega
    have h₂ : 2 ≤ n + 1 + 1 + 1 := by omega
    have h₃ : 3 ≤ n + 1 + 1 + 1 := by omega
    simp only [shift, frobeniusDerivCoeff, Nat.zero_le, h₁, h₂, h₃, ite_true,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    unfold d2 d1 lowerTerms d0 dPrev dPrev2
    simp only [h₁, h₂, ite_true, Nat.cast_add, Nat.cast_one,
      show n + 1 + 1 + 1 - 2 = n + 1 by omega, show n + 1 + 1 + 1 - 3 = n by omega,
      show n + 1 + 1 + 1 + 2 = n + 1 + 1 + 1 + 1 + 1 by omega,
      show n + 1 + 1 + 1 - 1 = n + 1 + 1 by omega]
    ring

theorem series_equation (C : FrobeniusCoefficients) {d : ℕ → ℂ} (hrec : C.recurrence d)
    {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hb : ∀ n, frobeniusScale d t n ≤ A)
    {x : ℂ} (hx : ‖x‖ < t) :
    C.P x * deriv (deriv (frobeniusSeries d)) x +
      C.Q x * deriv (frobeniusSeries d) x - C.U x * frobeniusSeries d x = 0 := by
  let e := frobeniusDerivCoeff d
  let e' := frobeniusDerivCoeff e
  have hb₀ : ∀ n, frobeniusScale d t n ≤ A * ((n : ℝ) + (0 : ℕ)) ^ (0 : ℕ) :=
    fun n => by simpa using hb n
  have hb₁ := frobenius_deriv_bound ht hA hb₀
  have hb₂ := frobenius_deriv_bound ht (div_nonneg hA ht.le) hb₁
  have hd : HasSum (fun n => d n * x ^ n) (frobeniusSeries d x) :=
    (frobenius_summable ht hb₀ hx).hasSum
  have he : HasSum (fun n => e n * x ^ n) (frobeniusSeries e x) :=
    (frobenius_summable ht hb₁ hx).hasSum
  have he' : HasSum (fun n => e' n * x ^ n) (frobeniusSeries e' x) :=
    (frobenius_summable ht hb₂ hx).hasSum
  have hP := (((hasSum_shift he' 0 C.p0).add (hasSum_shift he' 1 C.p1)).add
    (hasSum_shift he' 2 C.p2)).add (hasSum_shift he' 3 1)
  have hQ := (((hasSum_shift he 0 C.q0).add (hasSum_shift he 1 C.q1)).add
    (hasSum_shift he 2 C.q2)).add (hasSum_shift he 3 (2 * I))
  have hU := (hasSum_shift hd 0 C.u0).add (hasSum_shift hd 1 C.angular)
  have hall := (hP.add hQ).sub hU
  have hzero : (fun n => (((C.p0 : ℂ) * shift 0 e' n * x ^ n +
      C.p1 * shift 1 e' n * x ^ n + C.p2 * shift 2 e' n * x ^ n + 1 * shift 3 e' n * x ^ n) +
      (C.q0 * shift 0 e n * x ^ n + C.q1 * shift 1 e n * x ^ n +
        C.q2 * shift 2 e n * x ^ n + (2 * I) * shift 3 e n * x ^ n)) -
      ((C.u0 : ℂ) * shift 0 d n * x ^ n + C.angular * shift 1 d n * x ^ n)) = 0 := by
    funext n
    simp only [Pi.zero_apply, ← add_mul, ← sub_mul]
    rw [coefficient_identity C d n, hrec n, zero_mul]
  rw [hzero] at hall
  have hsum := hall.unique (hasSum_zero : HasSum (0 : ℕ → ℂ) 0)
  have hder := frobenius_series_derivatives ht hA hb hx
  have hnear : Filter.EventuallyEq (nhds x) (deriv (frobeniusSeries d)) (frobeniusSeries e) := by
    have hs : Metric.ball (0 : ℂ) t ∈ nhds x := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
    exact Filter.mem_of_superset hs fun y hy =>
      (frobenius_series_derivatives ht hA hb (mem_ball_zero_iff.mp hy)).1.deriv
  rw [hder.1.deriv, hnear.deriv_eq, hder.2.deriv]
  change C.P x * frobeniusSeries e' x + C.Q x * frobeniusSeries e x -
    C.U x * frobeniusSeries d x = 0
  unfold P Q U
  simpa only [pow_zero, pow_one, one_mul, mul_one, add_mul] using hsum

end FrobeniusCoefficients

open Complex

theorem frobenius_factored_step {k center a c h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hk : 0 < k) (hc : 0 ≤ center) (ha : 0 ≤ a) (hh : 0 < h) (hN : 3 ≤ N)
    (hrec : (frobeniusCoefficients k center a c).recurrence d)
    (hcheck : FrobeniusCheck k center a c h N) {x : ℂ} (hx : ‖x‖ < 4 * h / 3) :
    let z : ℂ := center + x
    let w : ℂ := z + 2 * (k : ℂ)
    AnalyticAt ℂ (frobeniusSeries d) x ∧
      z * w ^ 2 * deriv (deriv (frobeniusSeries d)) x +
        (2 * k * w + 2 * I * w ^ 3) * deriv (frobeniusSeries d) x -
        (a * w + 2 * c * k) * frobeniusSeries d x = 0 := by
  let C := frobeniusCoefficients k center a c
  let z : ℂ := center + x
  let w : ℂ := z + 2 * (k : ℂ)
  have ht : 0 < 4 * h / 3 := by positivity
  have hs := frobenius_tailStep_of_check hk hc ha hh hN hrec hcheck
  obtain ⟨A, hA, hb⟩ := frobenius_scaled_bound_all hh hs
  refine ⟨frobenius_analytic ht hb hx, ?_⟩
  have hP : C.P x = z * w ^ 2 := by
    simp only [C, z, w, FrobeniusCoefficients.P, frobeniusCoefficients]
    push_cast
    ring
  have hQ : C.Q x = 2 * k * w + 2 * I * w ^ 3 := by
    simp only [C, z, w, FrobeniusCoefficients.Q, frobeniusCoefficients]
    push_cast
    ring
  have hU : C.U x = a * w + 2 * c * k := by
    simp only [C, z, w, FrobeniusCoefficients.U, frobeniusCoefficients]
    push_cast
    ring
  simpa only [hP, hQ, hU] using C.series_equation hrec ht hA hb hx

end QG.Scalar.Barriers
