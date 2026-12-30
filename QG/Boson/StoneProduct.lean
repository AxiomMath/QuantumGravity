import QG.Recognition.Stone

/-! Weak derivatives of a product with locally Lipschitz unitary orbits. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Boson
open ScalarModel

private theorem norm_inverse_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t C : ℝ} {v : E} (ht : t ≠ 0) (h : ‖v‖ ≤ C * |t|) :
    ‖t⁻¹ • v‖ ≤ C := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr ht)]
  simpa only [mul_comm] using h

/-- A quadratic error at zero leaves the scalar derivative unchanged. -/
theorem weak_taylor {f g : ℝ → ℂ} {z : ℂ} {C : ℝ} (hg : HasDerivAt g z 0)
    (hf : ∀ᶠ t in 𝓝 0, ‖f t - g t‖ ≤ C * t ^ 2) : HasDerivAt f z 0 := by
  have h0 : f 0 - g 0 = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using hf.self_of_nhds) (norm_nonneg _)
  have he : HasDerivAt (fun t => f t - g t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, h0, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    apply norm_inverse_smul_le (show t ≠ 0 from ht₀)
    refine ht.trans_eq ?_
    rw [mul_assoc, ← pow_two, sq_abs]
  have hsum := he.add hg
  change HasDerivAt (fun t => f t - g t + g t) (0 + z) 0 at hsum
  simpa only [sub_add_cancel, zero_add] using hsum

private theorem weak_product_deriv {H : Hilbert} (U V : ℝ → Unitary H H)
    (hu : ∀ v, U 0 v = v) (hv : ∀ v, V 0 v = v) (x w : H.E) {D : ℝ}
    (hV : ∀ᶠ t in 𝓝 0, ‖V t x - x‖ ≤ D * |t|)
    (hw : ContinuousAt (fun t => U t w) 0) {a b : ℂ}
    (ha : HasDerivAt (fun t => ⟪w,U t x⟫_ℂ) a 0)
    (hb : HasDerivAt (fun t => ⟪w,V t x⟫_ℂ) b 0) :
    HasDerivAt (fun t => ⟪w,U t (V t x)⟫_ℂ) (a + b) 0 := by
  let r (t : ℝ) := ⟪w - U t w,U t (V t x - x)⟫_ℂ
  have hr0 : r 0 = 0 := by simp only [r, hv, sub_self, map_zero, inner_zero_right]
  have hr : HasDerivAt r 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, hr0, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hw' : Tendsto (fun t => U t w) (𝓝[≠] (0 : ℝ)) (𝓝 (U 0 w)) :=
      hw.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => ‖w - U t w‖ * D) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [hu, sub_self, norm_zero, zero_mul] using
        ((tendsto_const_nhds (x := w)).sub hw').norm.mul_const D
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hV.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    have hs := norm_inverse_smul_le (show t ≠ 0 from ht₀) ht
    calc
      _ ≤ ‖t⁻¹‖ * (‖w - U t w‖ * ‖U t (V t x - x)‖) := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖w - U t w‖ * ‖t⁻¹ • (V t x - x)‖ := by
        rw [norm_smul, (U t).norm_map, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hsplit : (fun t => ⟪w,U t (V t x)⟫_ℂ) =
      fun t => ⟪w,U t x⟫_ℂ + (⟪w,V t x⟫_ℂ - ⟪w,x⟫_ℂ) + r t := by
    funext t
    dsimp only [r]
    rw [inner_sub_left, (U t).inner_map_map]
    simp only [map_sub, inner_sub_right]
    ring
  rw [hsplit]
  have hsum := (ha.add (hb.sub_const ⟪w,x⟫_ℂ)).add hr
  change HasDerivAt (fun t => ⟪w,U t x⟫_ℂ + (⟪w,V t x⟫_ℂ - ⟪w,x⟫_ℂ) + r t) _ 0 at hsum
  simpa only [sub_zero, add_zero] using hsum

/-- Local Lipschitz bounds on the two orbits place the input in the Stone
generator domain. Its weak derivative is the sum of the two factor derivatives. -/
theorem stone_product {H : Hilbert} {A : Spectrum H} (U V : ℝ → Unitary H H)
    (ha : Stone A (fun t => (V t).trans (U t))) (hu : ∀ v, U 0 v = v) (hv : ∀ v, V 0 v = v)
    (x : H.E) (hx : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ‖U t x - x‖ ≤ C * |t|)
    (hy : ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ‖V t x - x‖ ≤ C * |t|) :
    ∃ y, Graph A.operator x y ∧
      ∀ (w : H.E) (a b : ℂ), ContinuousAt (fun t => U t w) 0 →
        HasDerivAt (fun t => ⟪w,U t x⟫_ℂ) a 0 →
        HasDerivAt (fun t => ⟪w,V t x⟫_ℂ) b 0 →
        Complex.I * ⟪w,y⟫_ℂ = a + b := by
  obtain ⟨C, hU⟩ := hx
  obtain ⟨D, hV⟩ := hy
  have hUV : ∀ᶠ t in 𝓝 (0 : ℝ), ‖U t (V t x) - x‖ ≤ (C + D) * |t| := by
    filter_upwards [hU, hV] with t ht htv
    calc
      _ = ‖(U t (V t x) - U t x) + (U t x - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖U t (V t x) - U t x‖ + ‖U t x - x‖ := norm_add_le _ _
      _ = ‖V t x - x‖ + ‖U t x - x‖ := by rw [← map_sub, (U t).norm_map]
      _ ≤ (C + D) * |t| := by
        rw [add_mul, add_comm (C * |t|)]
        exact add_le_add htv ht
  have hdom : x ∈ A.operator.domain := by
    apply (Recognition.derivativeDomain A ha.1 x).mpr
    refine ⟨(C + D) ^ 2, Eventually.frequently ?_⟩
    filter_upwards [hUV.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
    change ‖t⁻¹ • (U t (V t x) - x)‖ ^ 2 ≤ _
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_smul_le (show t ≠ 0 from ht₀) ht) 2
  let y := A.operator ⟨x, hdom⟩
  have hgraph : Graph A.operator x y := ⟨hdom, rfl⟩
  refine ⟨y, hgraph, fun w a b hw h₁ h₂ => ?_⟩
  have hd : HasDerivAt (fun t => U t (V t x)) (Complex.I • y) 0 := (ha.2 x y).mpr hgraph
  have hstrong := ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => ⟪w,U t (V t x)⟫_ℂ) ⟪w,Complex.I • y⟫_ℂ 0 at hstrong
  rw [inner_smul_right] at hstrong
  exact hstrong.unique (weak_product_deriv U V hu hv x w hV hw h₁ h₂)

end QG.Boson
