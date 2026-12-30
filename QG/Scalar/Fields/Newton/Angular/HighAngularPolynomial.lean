import QG.Scalar.Fields.Newton.Angular.HighDirectionalSeries
import QG.Scalar.Laboratory.Newton.Flow.NewtonJetComposition
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! Polynomial composition preserves the small angular jet bound. -/

noncomputable section

open Set
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet
open private restrict_increments from QG.Scalar.Fields.Newton.Angular.HighDirectionalSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

/-- Polarization controls the inner jets on the unit ball. Factoring the
polynomial by `X` supplies one small factor in every derivative of the
composition up to order three. -/
theorem high_angular_polynomial (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p : ℝ[X]) (hp : p.eval 0 = 0) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {f : ℕ → E → ℝ}, NewtonIncrements 6 f →
      ∀ (T : P →L[ℝ] E) {u : ℝ}, 0 < u → u ≤ 1 →
      (∀ n z, ‖z‖ ≤ 12 → |f n (T z)| ≤ B * u ^ 16) →
      ∀ n y, ‖y‖ ≤ 1 → NewtonJets 3 y (fun z => p.eval (f n (T z))) (C * u ^ 16) := by
  obtain ⟨q, hpq⟩ : Polynomial.X ∣ p :=
    Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero p).trans hp)
  have hqSmooth : ContDiff ℝ ∞ q.eval := by
    simpa only [Polynomial.coe_aeval_eq_eval] using q.contDiff_aeval (𝕜 := ℝ) ∞
  choose A hA using fun j : ℕ =>
    (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      (hqSmooth.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  let R := 1 + ∑ j ∈ Finset.range 4, max (A j) 0
  have hR : 0 < R := by dsimp only [R]; positivity
  have hOuter (x : ℝ) (hx : x ∈ Icc (-B) B) : NewtonJets 3 x q.eval R := by
    refine ⟨hqSmooth, fun j hj => ?_⟩
    have hSum : max (A j) 0 ≤ ∑ l ∈ Finset.range 4, max (A l) 0 :=
      Finset.single_le_sum (fun l _ => le_max_right (A l) 0) (Finset.mem_range.mpr (by omega))
    exact (hA j x hx).trans ((le_max_left _ _).trans (hSum.trans (by dsimp only [R]; linarith)))
  obtain ⟨K, hK, hJets⟩ := newton_uniform_jets (E := P) (F := ℝ)
    (by norm_num : (0 : ℝ) < 12) 3
  let Q := ((3 : ℕ).factorial : ℝ) * R * (max 1 (K * B)) ^ 3
  let C := (2 : ℝ) ^ 3 * (K * B) * Q
  have hMax : 0 < max 1 (K * B) := zero_lt_one.trans_le (le_max_left _ _)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro f hf T u hu hu₁ hSmall n y hy
  have hDiag (m : ℕ) : ∃ g : MultilinearMap ℝ (fun _ : Fin (m + 6) => E) ℝ,
      newtonIncrement f m = fun x => g (fun _ => x) := by
    obtain ⟨g, hg⟩ := hf m
    exact ⟨g.toMultilinearMap, hg⟩
  have hy' : ‖y‖ ≤ (12 : ℝ) / 12 := by norm_num; exact hy
  have hInnerSmall : NewtonJets 3 y (f n ∘ T) (K * (B * u ^ 16)) :=
    hJets (by positivity) (fun m => f m ∘ T) (restrict_increments T hDiag)
      (fun m z hz => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hSmall m z hz)
      n y hy'
  have hBudget : B * u ^ 16 ≤ B := mul_le_of_le_one_right hB.le (pow_le_one₀ hu.le hu₁)
  have hInner : NewtonJets 3 y (f n ∘ T) (K * B) :=
    hInnerSmall.mono (mul_le_mul_of_nonneg_left hBudget hK.le)
  have hInside : f n (T y) ∈ Icc (-B) B :=
    abs_le.mp ((hSmall n y (hy.trans (by norm_num))).trans hBudget)
  have hComp : NewtonJets 3 y (q.eval ∘ f n ∘ T) Q :=
    NewtonJets.comp (x := y) (f := f n ∘ T) (hOuter (f n (T y)) hInside) hInner
  have hEval : (fun z => p.eval (f n (T z))) =
      (fun z => (f n ∘ T) z * (q.eval ∘ f n ∘ T) z) := by
    funext z
    simp only [hpq, Polynomial.eval_mul, Polynomial.eval_X, Function.comp_apply]
  have hPrice : (2 : ℝ) ^ 3 * (K * (B * u ^ 16)) * Q = C * u ^ 16 := by
    dsimp only [C]
    ring
  rw [hEval, ← hPrice]
  exact hInnerSmall.mul hComp

end QG.Scalar.Fields
