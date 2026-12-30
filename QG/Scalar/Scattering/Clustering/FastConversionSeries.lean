import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import Mathlib.Analysis.Normed.Group.Tannery

/-! Summing the signed conversion limits under the common angular bound. -/

noncomputable section
open Filter ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c}

open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

private theorem conversion_dyad_hasSum (C : ℝ) :
    HasSum (fun k => C * ActiveBands.dyad k) (C * (4 / 3)) := by
  have h := (hasSum_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left C
  simpa only [ActiveBands.dyad, show (1 - (4 : ℝ)⁻¹)⁻¹ = 4 / 3 by norm_num] using h

private theorem conversion_series_bound_nonneg {X : ℕ → Op x.H} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, ‖X k‖ ≤ C * ActiveBands.dyad k) :
    Summable X ∧ ‖∑' k, X k‖ ≤ 2 * C := by
  have hsum := conversion_dyad_hasSum C
  have hnorm := hsum.summable.of_nonneg_of_le (fun k => norm_nonneg (X k)) hb
  refine ⟨hnorm.of_norm, ?_⟩
  calc
    _ ≤ ∑' k, ‖X k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, C * ActiveBands.dyad k := hnorm.tsum_le_tsum hb hsum.summable
    _ = C * (4 / 3) := hsum.tsum_eq
    _ ≤ _ := by linarith

/-- A common dyadic kernel price bounds the full operator series. -/
theorem fastConversion_series_bound {X : ℕ → Op x.H} {C : ℝ}
    (hb : ∀ k, ‖X k‖ ≤ C * ActiveBands.dyad k) :
    Summable X ∧ ‖∑' k, X k‖ ≤ 2 * C := by
  have hC : 0 ≤ C :=
    (norm_nonneg (X 0)).trans (by simpa only [ActiveBands.dyad, pow_zero, mul_one] using hb 0)
  exact conversion_series_bound_nonneg hC hb

/-- Scale convergence in operator norm on each band and strong free
convergence at one end pass to the varying-date, varying-scale sum. -/
theorem fastConversion_series (x : Realized c) (X : ℕ → ℝ → Op x.H) (Y : ℕ → Op x.H)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k a, ‖X k a‖ ≤ C * ActiveBands.dyad k)
    (hY : ∀ k, ‖Y k‖ ≤ C * ActiveBands.dyad k)
    (hK : ∀ k, Tendsto (X k) (𝓝[>] 0) (𝓝 (X k 0))) (out : Bool) (σ : ℂ)
    (hlim : ∀ k u, Tendsto (fun t => delayFreeConjugate x (X k 0) t u) (times out) (𝓝 (σ • Y k u)))
    {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (ht : Tendsto t atTop (times out)) :
    ∀ u, Tendsto (fun n => delayFreeConjugate x (∑' k, X k (a n)) (t n) u) atTop
      (𝓝 (σ • (∑' k, Y k) u)) := by
  intro u
  have hpoint (k : ℕ) :
      Tendsto (fun n => delayFreeConjugate x (X k (a n)) (t n) u) atTop (𝓝 (σ • Y k u)) := by
    have he : Tendsto (fun n => delayFreeConjugate x (X k (a n) - X k 0) (t n) u) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hd := (((hK k).comp ha).sub_const (X k 0)).norm.mul_const ‖u‖
      rw [sub_self, norm_zero, zero_mul] at hd
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => delayFreeConjugate_bound x (X k (a n) - X k 0) (t n) u) hd
    have h := he.add ((hlim k u).comp ht)
    simpa only [zero_add, Function.comp_apply, delayFreeConjugate_apply, sub_apply, map_sub,
      sub_add_cancel] using h
  have hsum := (conversion_dyad_hasSum C).summable
  have h := tendsto_tsum_of_dominated_convergence (hsum.mul_right ‖u‖) hpoint
    (Eventually.of_forall fun n k =>
      (delayFreeConjugate_bound x (X k (a n)) (t n) u).trans
        (mul_le_mul_of_nonneg_right (hb k (a n)) (norm_nonneg u)))
  have hsumY : Summable Y := (conversion_series_bound_nonneg hC hY).1
  let E := ContinuousLinearMap.apply ℂ x.H.E u
  have he : (∑' k, σ • Y k u) = σ • (∑' k, Y k) u := ((σ • E).hasSum hsumY.hasSum).tsum_eq
  rw [he] at h
  refine h.congr fun n => ?_
  let En := ContinuousLinearMap.apply ℂ x.H.E (x.F.free (t n) u)
  let Fn := (x.F.free (-(t n))).comp En
  exact (Fn.hasSum (fastConversion_series_bound (fun k => hb k (a n))).1.hasSum).tsum_eq

end QG.Scalar.Scattering
