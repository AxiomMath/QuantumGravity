import QG.Scalar.Fields.Newton.Activation.ShortPolynomialTaylor
import QG.Scalar.Fields.Newton.Activation.ShortPolynomialColumn
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial

/-! Identification of the Taylor coefficients of the operator column. -/

noncomputable section

open Filter Set Polynomial
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- An order-`m+1` remainder on a nondegenerate interval determines the
Taylor coefficients through order `m`, also at the endpoints. -/
private theorem high_polynomial_coefficients (m : ℕ) (p : ℝ[X]) {d K t : ℝ}
    (hd : 0 < d) (ht : t ∈ Icc (-d) d) {v : ℕ → ℝ}
    (hRem : ∀ s ∈ Icc (-d) d,
      |p.eval s - ∑ i ∈ Finset.range (m+1), v i * (s-t)^i| ≤ K*|s-t|^(m+1)) :
    ∀ i ≤ m, v i = iteratedDeriv i p.eval t / (i.factorial:ℝ) := by
  obtain ⟨l, hlNe, hl, hPoints⟩ :
      ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝 0 ∧ ∀ᶠ x in l, x ≠ 0 ∧ x+t ∈ Icc (-d) d := by
    by_cases ht' : t < d
    · refine ⟨𝓝[>] (0:ℝ), inferInstance, nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ht'))] with x hx hx'
      exact ⟨ne_of_gt hx, ⟨by linarith only [ht.1, (show 0 < x from hx)],
        by linarith only [(show x < d-t from hx')]⟩⟩
    · have hNeg : -d < t := by linarith [le_of_not_gt ht']
      refine ⟨𝓝[<] (0:ℝ), inferInstance, nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ)),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_neg.mpr hNeg))] with x hx hx'
      exact ⟨ne_of_lt hx, ⟨by linarith only [(show -d-t < x from hx')],
        by linarith only [ht.2, (show x < 0 from hx)]⟩⟩
  let _ : l.NeBot := hlNe
  let Q (x : ℝ) := ∑ i ∈ Finset.range (m+1), v i*x^i
  let f (x : ℝ) := p.eval (x+t) - Q x
  have hp : AnalyticAt ℝ (fun x => p.eval (x+t)) 0 := by
    simpa only [coe_aeval_eq_eval] using
      (show AnalyticAt ℝ (fun x : ℝ => x+t) 0 by fun_prop).aeval_polynomial p
  have hQ : AnalyticAt ℝ Q 0 := Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop
  have hf : AnalyticAt ℝ f 0 := hp.fun_sub hQ
  have hOrder : (↑(m+1):ℕ∞) ≤ analyticOrderAt f 0 := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hkM : k < m+1 := by exact_mod_cast hk ▸ hlt
    obtain ⟨g, hg, hg₀, hEq⟩ := (hf.analyticOrderAt_eq_natCast).mp hk.symm
    have hBound : ∀ᶠ x in l, |g x| ≤ K*|x|^(m+1-k) := by
      filter_upwards [hPoints, hEq.filter_mono hl] with x hx he
      have hR : |f x| ≤ K*|x|^(m+1) := by
        simpa only [f, Q, add_sub_cancel_right] using hRem (x+t) hx.2
      rw [he, sub_zero, smul_eq_mul, abs_mul, abs_pow,
        ← Nat.add_sub_of_le hkM.le, pow_add, ← mul_left_comm] at hR
      exact le_of_mul_le_mul_left hR (pow_pos (abs_pos.mpr hx.1) _)
    have hId : Tendsto (fun x : ℝ => x) l (𝓝 0) := tendsto_id.mono_left hl
    have hZero : Tendsto (fun x : ℝ => K*|x|^(m+1-k)) l (𝓝 0) := by
      simpa only [abs_zero, zero_pow (Nat.sub_ne_zero_of_lt hkM), mul_zero] using
        (hId.abs.pow (m+1-k)).const_mul K
    have hG := (hg.continuousAt.tendsto.mono_left hl).abs
    exact hg₀ (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hG hZero hBound) (abs_nonneg _)))
  intro i hi
  have hi' : i ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hDerivZero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp hOrder
    i (Finset.mem_range.mp hi')
  have hQDeriv : iteratedDeriv i Q 0 = v i*(i.factorial:ℝ) := by
    have hTerm (k : ℕ) (_ : k ∈ Finset.range (m+1)) :
        ContDiffAt ℝ (i:ℕ) (fun x : ℝ => v k*x^k) 0 := by fun_prop
    unfold Q
    rw [iteratedDeriv_fun_sum hTerm]
    calc
      _ = ∑ k ∈ Finset.range (m+1), v k * (if i = k then (k.factorial:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [iteratedDeriv_const_mul_field (v k) (fun x : ℝ => x^k), iteratedDeriv_fun_pow_zero]
        by_cases h : i = k <;> simp [h]
      _ = _ := by simp only [mul_ite, mul_zero, Finset.sum_ite_eq_of_mem _ _ _ hi']
  have hCoeff : iteratedDeriv i p.eval t - v i*(i.factorial:ℝ) = 0 := by
    dsimp only [f] at hDerivZero
    rw [iteratedDeriv_fun_sub hp.contDiffAt hQ.contDiffAt,
      iteratedDeriv_comp_add_const i p.eval t, hQDeriv] at hDerivZero
    simpa only [zero_add] using hDerivZero
  have hFactorial : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  exact (eq_div_iff hFactorial).mpr (sub_eq_zero.mp hCoeff).symm

/-- The Taylor column uses the actual derivatives of the scalar polynomial.
The remainder price is uniform in the polynomial degree and the operator. -/
theorem high_polynomial_column (m : ℕ) {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ K ≥ (1:ℝ), ∀ (p : ℝ[X]) {H : Hilbert} {A : Op H} {R t : ℝ},
      IsSelfAdjoint A → ‖A‖ ≤ R → |t| ≤ d → (R ≤ d ∨ |t| ≤ d/2) →
      (∀ s ∈ Icc (-R) R, |p.eval s| ≤ B) →
      (∀ i ≤ m+1, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B) →
      let u := fun (s : ℝ) (i : ℕ) => iteratedDeriv i p.eval s / (i.factorial:ℝ)
      (∀ i ≤ m, |u t i| ≤ K) ∧ (∀ i, Continuous (fun s => u s i)) ∧
      (∀ s, u s 0 = p.eval s ∧ u s 1 = deriv p.eval s ∧
        u s 2 = deriv (deriv p.eval) s / 2) ∧
      let Y := A - t • 1
      let Z := ∑ i ∈ Finset.range (m+1), u t i • Y^i
      ‖aeval A p‖ ≤ B ∧ ∀ w : H.E,
        ‖(aeval A p) w - Z w‖ ≤ K * ‖(Y^(m+1)) w‖ := by
  obtain ⟨K, hK, taylor⟩ := short_polynomial_taylor m hd hB
  refine ⟨K, hK, ?_⟩
  intro p H A R t hA hNorm ht hHalf hValue hDeriv u
  let C := max d R
  have hValues (s : ℝ) (hs : s ∈ Icc (-C) C) : |p.eval s| ≤ B := by
    rcases le_total d R with h | h
    · exact hValue s (by simpa only [C, max_eq_right h] using hs)
    · simpa only [iteratedDeriv_zero] using
        hDeriv 0 (Nat.zero_le _) s (by simpa only [C, max_eq_left h] using hs)
  have hHalf' : C ≤ d ∨ |t| ≤ d/2 := hHalf.imp (max_le le_rfl) id
  obtain ⟨v, _, hV, hRem⟩ := taylor p ht hHalf' hValues hDeriv
  have hSubset (r : ℝ) (hr : r ≤ C) : Icc (-r) r ⊆ Icc (-C) C :=
    Icc_subset_Icc (neg_le_neg hr) hr
  have hExact (i : ℕ) (hi : i ≤ m) : v i = u t i :=
    high_polynomial_coefficients m p hd (abs_le.mp ht)
      (fun s hs => hRem s (hSubset d (le_max_left _ _) hs)) i hi
  refine ⟨fun i hi => hExact i hi ▸ hV i hi, ?_, ?_, ?_⟩
  · intro i
    have hp : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
    exact (hp.continuous_iteratedDeriv i (by simp)).div_const _
  · intro s
    have hTwo : iteratedDeriv 2 p.eval = deriv (deriv p.eval) := by
      rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    norm_num [u, iteratedDeriv_one, hTwo, Nat.factorial_succ]
  · apply short_polynomial_column m hA hNorm p (zero_le_one.trans hK) hB hValue
    intro s hs
    have hSum : (∑ i ∈ Finset.range (m+1), v i*(s-t)^i) =
        ∑ i ∈ Finset.range (m+1), u t i*(s-t)^i :=
      Finset.sum_congr rfl fun i hi => by rw [hExact i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [← hSum]
    exact hRem s (hSubset R (le_max_right _ _) hs)

end QG.Scalar.Fields
