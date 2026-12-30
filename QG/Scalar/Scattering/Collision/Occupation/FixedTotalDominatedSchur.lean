import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSchurPairing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A two-sided Schur majorant upgrades pointwise kernel convergence
to uniform form convergence on each fixed input. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering

/-- The incoming weighted integral tends to zero by dominated convergence.
A uniform outgoing weighted integral makes the corresponding Wick pairing
error uniform over the output tests. The measure may be the shared-spectator
phase measure times the spectator spin counting measure. -/
theorem exists_schurFormError_of_dominated {X Y I : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter I} [l.IsCountablyGenerated] {K : I → X → ℂ} {H : X → ℝ≥0∞}
    (u : X → ℂ) (v : Y → X → ℂ) (N : Y → ℝ) (C : ℝ)
    (hu : Measurable u) (hv : ∀ y, Measurable (v y)) (hN : ∀ y, 0 ≤ N y) (hC : 0 ≤ C)
    (hm : ∀ᶠ i in l, Measurable (K i))
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖K i x‖ₑ ≤ H x)
    (hfin : (∫⁻ x, H x * ‖u x‖ₑ ^ (2 : ℕ) ∂μ) ≠ ∞)
    (hout : ∀ y, (∫⁻ x, H x * ‖v y x‖ₑ ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C ^ 2 * N y ^ 2))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => K i x) l (𝓝 0)) :
    ∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, 0 ≤ r i ∧ ∀ y,
      ‖∫ x, conj (v y x) * K i x * u x ∂μ‖ ≤ r i * N y := by
  let A (i : I) : ℝ≥0∞ := ∫⁻ x, ‖K i x‖ₑ * ‖u x‖ₑ ^ (2 : ℕ) ∂μ
  have hA : Tendsto A l (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence _ ?_ ?_ hfin ?_
    · exact hm.mono fun i hi => hi.enorm.mul (hu.enorm.pow_const 2)
    · exact hd.mono fun i hi => hi.mono fun x hx => mul_le_mul' hx le_rfl
    · refine hlim.mono fun x hx => ?_
      simpa only [Function.comp_apply, enorm_zero, zero_mul] using
        ENNReal.Tendsto.mul_const ((continuous_enorm.tendsto (0 : ℂ)).comp hx)
          (Or.inr (by simp))
  let r (i : I) := Real.sqrt (A i).toReal * C
  have hr : Tendsto r l (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hA
    simpa only [r, Function.comp_apply, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul] using
      h.sqrt.mul_const C
  refine ⟨r, hr, ?_⟩
  filter_upwards [hm, hd] with i hKi hHi
  have hAi : A i ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_ae (hHi.mono fun _ hx => mul_le_mul' hx le_rfl))
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hC, fun y => ?_⟩
  let w (x : X) := ENNReal.ofReal (Real.sqrt ‖K i x‖)
  let f (x : X) := w x * ‖u x‖ₑ
  let g (x : X) := w x * ‖v y x‖ₑ
  have hw : Measurable w := hKi.norm.sqrt.ennreal_ofReal
  have hf : Measurable f := hw.mul hu.enorm
  have hg : Measurable g := hw.mul (hv y).enorm
  have hw2 (x : X) : w x ^ (2 : ℕ) = ‖K i x‖ₑ := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ofReal_norm]
  have hf2 : (∫⁻ x, f x ^ (2 : ℕ) ∂μ) = A i := by simp only [f, mul_pow, hw2, A]
  have hg2 : (∫⁻ x, g x ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C ^ 2 * N y ^ 2) := by
    simp only [g, mul_pow, hw2]
    exact (lintegral_mono_ae (hHi.mono fun _ hx => mul_le_mul' hx le_rfl)).trans (hout y)
  have he (x : X) : ‖conj (v y x) * K i x * u x‖ₑ = f x * g x := by
    rw [enorm_mul, enorm_mul, RCLike.enorm_conj, ← hw2]
    simp only [f, g, pow_two]
    ac_rfl
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h2 hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two, hf2] at h
  have hroot (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (a ^ 2) ^ (1/2 : ℝ) = ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hrootA : A i ^ (1/2 : ℝ) = ENNReal.ofReal (Real.sqrt (A i).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hAi, ← Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hroot _ (Real.sqrt_nonneg _)
  have hrootC : ENNReal.ofReal (C ^ 2 * N y ^ 2) ^ (1/2 : ℝ) = ENNReal.ofReal (C * N y) := by
    rw [← mul_pow]
    exact hroot _ (mul_nonneg hC (hN y))
  apply ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (hN y)) |>.mp
  rw [ofReal_norm]
  calc
    _ ≤ ∫⁻ x, ‖conj (v y x) * K i x * u x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, f x * g x ∂μ := lintegral_congr he
    _ ≤ _ := h.trans (by
      refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hg2 (by norm_num))).trans_eq ?_
      rw [hrootA, hrootC, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      exact (mul_assoc _ _ _).symm)


end QG.Scalar.Scattering
