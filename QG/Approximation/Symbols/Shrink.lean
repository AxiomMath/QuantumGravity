import QG.Approximation.Symbols.Window

/-! Scale order, tag choice and frequency in that order. The first threshold depends only on the open Schwartz test. The final frequency threshold can depend on the chosen tags. -/

noncomputable section
open Set Filter SchwartzMap
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {K k n : ℕ} {R : ℝ} {X : Type}

def highFrequency (X : Type) : Filter (ℕ × X × ℝ) :=
  atTop.bind fun K => (⊤ : Filter X).bind fun x =>
    atTop.map fun R => (K,x,R)

theorem highFrequency_iff {p : ℕ × X × ℝ → Prop} :
    (∀ᶠ u in highFrequency X, p u) ↔
      ∀ᶠ K in atTop, ∀ x, ∀ᶠ R in atTop, p (K,x,R) := by
  simp only [highFrequency,eventually_bind,eventually_top,eventually_map]

def shrink (hR : 0 < R) : Space3 ≃L[ℝ] Space3 where
  toFun k := R⁻¹ • k
  invFun k := R • k
  left_inv _ := smul_inv_smul₀ hR.ne' _
  right_inv _ := inv_smul_smul₀ hR.ne' _
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilateSpectrum (K : ℕ) (R : ℝ) : SpectrumTest →L[ℝ] SpectrumTest :=
  if h : 0 < R then (R⁻¹^K) • compCLMOfContinuousLinearEquiv ℝ (shrink h) else 0

theorem dilateSpectrum_apply (hR : 0 < R) (f : SpectrumTest) (x : Space3) :
    dilateSpectrum K R f x = (R⁻¹^K) • f (R⁻¹ • x) := by
  rw [dilateSpectrum,dite_eq_left hR]
  rfl

theorem shrink_bound (hR : 1 ≤ R) (f : SpectrumTest) (k n : ℕ)
    (hr : 0 < R) :
    SchwartzMap.seminorm ℝ k n (compCLMOfContinuousLinearEquiv ℝ (shrink hr) f) ≤
      R^k * SchwartzMap.seminorm ℝ k n f := by
  refine seminorm_le_bound ℝ _ _ _ (mul_nonneg (pow_nonneg hr.le _) (apply_nonneg _ _)) ?_
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f (R⁻¹ • y)) x‖ ≤ _
  rw [iteratedFDeriv_comp_const_smul R⁻¹ (f.smooth n)]
  calc
    _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (R⁻¹ • x)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))) (by positivity)
    _ = R^k * (‖R⁻¹ • x‖^k * ‖iteratedFDeriv ℝ n f (R⁻¹ • x)‖) := by
      rw [← mul_assoc,← mul_pow,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        mul_inv_cancel_left₀ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_seminorm ℝ _ _ _ _) (by positivity)

theorem dilateSpectrum_limit (f : X → SpectrumTest) :
    Tendsto (fun u : ℕ × X × ℝ => dilateSpectrum u.1 u.2.2 (f u.2.1)) (highFrequency X)
      (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ Space3 ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  rw [highFrequency_iff]
  filter_upwards [eventually_gt_atTop k] with K hK
  intro x
  let w := SchwartzMap.seminorm ℝ k n (f x)
  have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (K-k)).mul_const w
  rw [zero_pow (Nat.sub_pos_of_lt hK).ne',zero_mul] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds hε),eventually_ge_atTop (1:ℝ)] with R he hR
  have hr := zero_lt_one.trans_le hR
  change SchwartzMap.seminorm ℝ k n (dilateSpectrum K R (f x) - 0) < ε
  rw [sub_zero,dilateSpectrum,dite_eq_left hr,smul_apply,map_smul_eq_mul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (shrink_bound hR (f x) k n hr) (by positivity)).trans_lt ?_
  rw [← mul_assoc,show R⁻¹ ^ K * R ^ k = R⁻¹ ^ (K-k) by
    rw [inv_pow,inv_pow,pow_sub₀ _ hr.ne' hK.le]; field_simp]
  exact he

end QG.Approximation
