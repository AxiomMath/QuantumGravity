import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import Mathlib.Analysis.Normed.Group.Tannery

/-! Strong exponentiation of a uniformly bounded fixed-piece generator. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private delayFreeConjugate_bound
  tendsto_apply_uniformly_bounded delayFreeConjugate_projection from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

private theorem delayStrongExp {H : Hilbert} {l : Filter ℝ}
    {B : ℝ → Op H} {Y : Op H} {K : ℝ} (hB : ∀ t, ‖B t‖ ≤ K)
    (h : ∀ v, Tendsto (fun t => B t v) l (𝓝 (Y v))) (v : H.E) :
    Tendsto (fun t => exp (B t) v) l (𝓝 (exp Y v)) := by
  have hpow (j : ℕ) :
      Tendsto (fun t => (B t ^ j) v) l (𝓝 ((Y ^ j) v)) := by
    induction j with
    | zero => simpa only [pow_zero, one_apply_eq_self] using tendsto_const_nhds (x := v)
    | succ j ih =>
      simpa only [pow_succ', mul_apply_eq_comp] using
        tendsto_apply_uniformly_bounded (fun t w => (B t).le_of_opNorm_le (hB t) w)
          ih (h ((Y ^ j) v))
  have hs (A : Op H) :
      (∑' j : ℕ, ((j.factorial : ℂ)⁻¹) • (A ^ j) v) = exp A v := by
    have he := (ContinuousLinearMap.apply ℂ H.E v).hasSum
      (exp_series_hasSum_exp' (𝕂 := ℂ) A)
    exact he.tsum_eq
  have hsum := (Real.summable_pow_div_factorial K).mul_right ‖v‖
  have ht := tendsto_tsum_of_dominated_convergence hsum
    (fun j => (hpow j).const_smul ((j.factorial : ℂ)⁻¹))
    (Eventually.of_forall fun t j => by
      have hn : ‖(B t ^ j) v‖ ≤ K ^ j * ‖v‖ :=
        by
          cases j with
          | zero => simp only [pow_zero, one_apply_eq_self, one_mul, le_refl]
          | succ j =>
            exact (B t ^ (j + 1)).le_of_opNorm_le
              ((norm_pow_le' _ (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) (hB t) _)) v
      rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn (by positivity))
  simpa only [hs] using ht

private theorem delayConjugateExp {c : Constants} (x : Realized c) (T : Op x.H) (t : ℝ) :
    delayFreeConjugate x (exp T) t = exp (delayFreeConjugate x T t) := by
  have h : SemiconjBy (x.F.free (-t)) T (delayFreeConjugate x T t) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, delayFreeConjugate_apply, delay_free_cancel]
  have he := h.exp_right
  apply ContinuousLinearMap.ext
  intro v
  have hw := DFunLike.congr_fun he.eq (x.F.free t v)
  change x.F.free (-t) (exp T (x.F.free t v)) =
    exp (delayFreeConjugate x T t) (x.F.free (-t) (x.F.free t v)) at hw
  have hinv : x.F.free (-t) (x.F.free t v) = v := by
    simpa only [neg_neg] using delay_free_cancel x (-t) v
  rw [hinv] at hw
  exact hw

private theorem delayExp_difference_supported {H : Hilbert} (P A B : Op H)
    (hA : ∀ v, P (A v) = A v) (hB : ∀ v, P (B v) = B v)
    (v : H.E) : P (exp A v - exp B v) = exp A v - exp B v := by
  let Q : Op H := 1 - P
  have hAn : SemiconjBy Q A 0 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [Q, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hA, sub_self, zero_apply]
  have hBn : SemiconjBy Q B 0 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [Q, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hB, sub_self, zero_apply]
  have hA' : Q (exp A v) = Q v := by
    simpa only [exp_zero, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hAn.exp_right.eq v
  have hB' : Q (exp B v) = Q v := by
    simpa only [exp_zero, mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun hBn.exp_right.eq v
  have hzero : Q (exp A v - exp B v) = 0 := by rw [map_sub, hA', hB', sub_self]
  change (exp A v - exp B v) - P (exp A v - exp B v) = 0 at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The exponential of a bounded generator has the same signed strong
comparison as the exponential of its limit, in each fixed energy graph
when the generator and limit have outputs in one bounded energy band. -/
theorem delayExp_graph_tendsto {c : Constants} (x : Realized c)
    {S : Set ℝ} (hS : MeasurableSet S) {R : ℝ} (hR : 0 ≤ R) (hSR : S ⊆ Icc 0 R)
    (X Y : Op x.H) (l : Filter ℝ)
    (hX : ∀ v, x.F.energy.P S (X v) = X v) (hY : ∀ v, x.F.energy.P S (Y v) = Y v)
    (hlim : ∀ v, Tendsto (fun t => delayFreeConjugate x X t v) l (𝓝 (Y v)))
    (p : ℝ) (v : x.H.E) :
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power p) (delayFreeConjugate x (exp X) t v - exp Y v) (y t)) ∧
      Tendsto y l (𝓝 0) := by
  have hbound (t) : ‖delayFreeConjugate x X t‖ ≤ ‖X‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (delayFreeConjugate_bound x X t)
  simp only [delayConjugateExp]
  have h := delayStrongExp hbound hlim v
  have hzero : Tendsto (fun t => exp (delayFreeConjugate x X t) v - exp Y v) l (𝓝 0) := by
    simpa only [sub_self] using h.sub_const (exp Y v)
  exact delay_graph_tendsto x.F.energy hS hR hSR hzero fun t =>
    delayExp_difference_supported (x.F.energy.P S) _ _
      (delayFreeConjugate_projection x hS X hX t) hY v

end QG.Scalar.Scattering
