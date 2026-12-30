import QG.Scalar.Scattering.Collision.Mixed.MixedRestDuhamelKernel

/-! Time measurability and product-L² prices for the two-crossing term. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Strong continuity in the middle and norm continuity of either dressed
column give time measurability of the actual product-L² kernel. -/
theorem continuous_crossingKernelLp_of_strong {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] {K : S → H →L[ℂ] H} (hK : ∀ v, Continuous (fun s => K s v))
    {C : ℝ} (hKB : ∀ s, ‖K s‖ ≤ C)
    {f : S → Lp H 2 μ} {g : S → Lp H 2 ν} (hf : Continuous f) (hg : Continuous g)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    Continuous (fun s => crossingKernelLp (K s) (f s) (g s) hω hM hωB) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact tendsto_crossingKernelLp_of_strong_of_cols (Eventually.of_forall hKB) (hKB s)
    (fun v => (hK v).continuousAt) hf.continuousAt hg.continuousAt hω hM hωB

private theorem crossingKernelLp_sub_operator (A B : H →L[ℂ] H)
    (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    crossingKernelLp A f g hω hM hωB - crossingKernelLp B f g hω hM hωB =
      crossingKernelLp (A-B) f g hω hM hωB := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (crossingKernelLp A f g hω hM hωB)
    (crossingKernelLp B f g hω hM hωB), coe_crossingKernelLp A f g hω hM hωB,
    coe_crossingKernelLp B f g hω hM hωB, coe_crossingKernelLp (A-B) f g hω hM hωB]
    with z hz ha hb hc
  rw [hz, Pi.sub_apply, ha, hb, hc, sub_apply, inner_sub_right, mul_sub]

/-- A product-L² estimate including the exact change of the middle
operator and of either endpoint column. -/
theorem norm_crossingKernelLp_sub_le (A B : H →L[ℂ] H)
    (f₁ f₂ : Lp H 2 μ) (g₁ g₂ : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M) :
    ‖crossingKernelLp A f₁ g₁ hω hM hωB - crossingKernelLp B f₂ g₂ hω hM hωB‖ ≤
      M * (‖A-B‖ * ‖f₁‖ * ‖g₁‖ +
        ‖B‖ * (‖f₁-f₂‖ * ‖g₁‖ + ‖f₂‖ * ‖g₁-g₂‖)) := by
  let L := crossingKernelLp A f₁ g₁ hω hM hωB
  let T := crossingKernelLp B f₁ g₁ hω hM hωB
  let R := crossingKernelLp B f₂ g₂ hω hM hωB
  calc
    ‖L-R‖ ≤ ‖L-T‖ + ‖T-R‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * ‖A-B‖ * ‖f₁‖ * ‖g₁‖ +
        M * ‖B‖ * (‖f₁-f₂‖ * ‖g₁‖ + ‖f₂‖ * ‖g₁-g₂‖) := by
      have h := norm_crossingKernelLp_le (A-B) f₁ g₁ hω hM hωB
      rw [← crossingKernelLp_sub_operator] at h
      exact add_le_add h (norm_crossingKernelLp_sub_cols_le B f₁ f₂ g₁ g₂ hω hM hωB)
    _ = _ := by ring

/-- The measured kernel is bounded by the two column norms, the middle
operator norm and the volume of the time triangle. -/
theorem norm_mixedRestDuhamelKernel_le
    (K : ℝ × ℝ → H →L[ℂ] H) (f : ℝ × ℝ → Lp H 2 μ) (g : ℝ × ℝ → Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M C B D : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M)
    (h : ∀ s ∈ mixedDuhamelTimes, ‖K s‖ ≤ C ∧ ‖f s‖ ≤ B ∧ ‖g s‖ ≤ D) :
    ‖mixedRestDuhamelKernel K f g hω hM hωB‖ ≤
      M * C * B * D * mixedDuhamelMeasure.real univ := by
  rw [mixedRestDuhamelKernel, norm_neg]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_mixedDuhamelTimes] with s hs
  obtain ⟨hK, hf, hg⟩ := h s hs
  exact (norm_crossingKernelLp_le (K s) (f s) (g s) hω hM hωB).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK hM) hf
      (norm_nonneg _) (mul_nonneg hM hC)) hg (norm_nonneg _) (by positivity))

/-- A uniform norm change of the dressed columns and of the full middle
evolution gives the corresponding weighted Duhamel bound. -/
theorem norm_mixedRestDuhamelKernel_sub_le
    (K L : ℝ × ℝ → H →L[ℂ] H) (f f' : ℝ × ℝ → Lp H 2 μ) (g g' : ℝ × ℝ → Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {M C B D ε F G : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hF : 0 ≤ F) (_hG : 0 ≤ G)
    (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ M)
    (hi : Integrable (fun s => crossingKernelLp (K s) (f s) (g s) hω hM hωB) mixedDuhamelMeasure)
    (hi' : Integrable (fun s => crossingKernelLp (L s) (f' s) (g' s) hω hM hωB) mixedDuhamelMeasure)
    (h : ∀ s ∈ mixedDuhamelTimes,
      ‖K s - L s‖ ≤ ε ∧ ‖L s‖ ≤ C ∧ ‖f s‖ ≤ B ∧ ‖f' s‖ ≤ B ∧ ‖g s‖ ≤ D ∧
        ‖f s-f' s‖ ≤ F ∧ ‖g s-g' s‖ ≤ G) :
    ‖mixedRestDuhamelKernel K f g hω hM hωB - mixedRestDuhamelKernel L f' g' hω hM hωB‖ ≤
      M * (ε * B * D + C * (F * D + B * G)) * mixedDuhamelMeasure.real univ := by
  simp only [mixedRestDuhamelKernel]
  rw [neg_sub_neg, norm_sub_rev, ← integral_sub hi hi']
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_mixedDuhamelTimes] with s hs
  obtain ⟨hKL, hL, hf, hf', hg, hff, hgg⟩ := h s hs
  exact (norm_crossingKernelLp_sub_le (K s) (L s) (f s) (f' s) (g s) (g' s)
    hω hM hωB).trans (by gcongr)

end QG.Scalar.Scattering
