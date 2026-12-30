import QG.Scalar.Measurements.Stations.Cells.StationCellMass
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Derivative energy and skew pairing on the span of two cell profiles. -/

open MeasureTheory
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Derivative energy is uniformly comparable to the squared norm of the two coefficients. -/
theorem stationCellCombination_energy {n : ℕ} (f : Fin n × Bool → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ Set.Ioo (-(1/3:ℝ)) (1/3))
    (hPair : ∀ i j, (∫ t : ℝ, deriv (f i) t * f j t - f i t * deriv (f j) t) =
      if i.1 = j.1 then (if i.2 = j.2 then 0 else if i.2 then -1 else 1) else 0) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ a : Fin n × Bool → ℝ, (∑ i, (a i)^2) = 1 →
      ∀ s t : ℝ,
        let u := fun x => s*stationCellMix f a x + t*stationCellMix f (stationCellQuarter a) x
        c*(s^2+t^2) ≤ (∫ x : ℝ, (deriv u x)^2) ∧
        (∫ x : ℝ, (deriv u x)^2) ≤ C*(s^2+t^2) := by
  obtain ⟨c, hc, C, hC, hMass⟩ := stationCellMass f hf hPair
  refine ⟨c, hc, C, hC, fun a ha s t => ?_⟩
  have hn : 0 ≤ s^2 + t^2 := add_nonneg (sq_nonneg s) (sq_nonneg t)
  by_cases hz : s^2 + t^2 = 0
  · have hs : s = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
      (by nlinarith [sq_nonneg t])
    have ht : t = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
      (by nlinarith [sq_nonneg s])
    simp [hs, ht]
  · let r := Real.sqrt (s^2 + t^2)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne hn (Ne.symm hz))
    have hr₂ : r^2 = s^2 + t^2 := Real.sq_sqrt hn
    have hunit : (s/r)^2 + (t/r)^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← hr₂, div_self (pow_ne_zero 2 hr.ne')]
    let b := fun i => (s/r) * a i + (t/r) * stationCellQuarter a i
    obtain ⟨hlo, hhi⟩ := hMass b (stationCellQuarter_norm a ha hunit)
    have hscale :
        (fun x => s*stationCellMix f a x + t*stationCellMix f (stationCellQuarter a) x) =
          fun x => r * stationCellMix f b x := by
      funext x
      simp only [stationCellMix, Finset.mul_sum, ← Finset.sum_add_distrib, b]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hscale]
    simp only [deriv_const_mul_field, mul_pow, integral_const_mul, hr₂]
    rw [mul_comm c, mul_comm C]
    exact ⟨mul_le_mul_of_nonneg_left hlo hn, mul_le_mul_of_nonneg_left hhi hn⟩

/-- The normalized skew pairing on two linear combinations is their coefficient determinant. -/
theorem stationCellCombination_skew {u v : ℝ → ℝ} {B : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : -(∫ x in (0:ℝ)..B, u x * deriv v x - deriv u x * v x) = 1)
    (s t s' t' : ℝ) :
    let f := fun x => s*u x + t*v x
    let g := fun x => s'*u x + t'*v x
    (-(∫ x in (0:ℝ)..B, f x * deriv g x - deriv f x * g x)) = s*t' - t*s' := by
  intro f g
  have hderiv (p q x : ℝ) :
      deriv (fun y => p*u y + q*v y) x = p*deriv u x + q*deriv v x := by
    rw [deriv_fun_add ((hu.differentiable (by simp)).differentiableAt.const_mul p)
      ((hv.differentiable (by simp)).differentiableAt.const_mul q),
      deriv_const_mul_field, deriv_const_mul_field]
  have hpoint (x : ℝ) :
      f x * deriv g x - deriv f x * g x =
        (s*t' - t*s') * (u x * deriv v x - deriv u x * v x) := by
    dsimp [f, g]
    rw [hderiv, hderiv]
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hpoint x),
    intervalIntegral.integral_const_mul, ← mul_neg, h, mul_one]

end QG.Scalar.Measurements.Stations
