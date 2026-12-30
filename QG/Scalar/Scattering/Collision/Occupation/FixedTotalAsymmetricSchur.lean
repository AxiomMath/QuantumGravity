import QG.Scalar.Scattering.Collision.Occupation.FixedTotalDominatedSchur

/-! Uniform form convergence with a factored, one-sided square majorant. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering

/-- Place the square of the kernel envelope on whichever wave is
controlled by the available row moment. -/
theorem exists_asymmetricSchurFormError_of_dominated {X Y I : Type*}
    [MeasurableSpace X] {μ : Measure X} {l : Filter I} [l.IsCountablyGenerated]
    {K : I → X → ℂ} (u : X → ℂ) (v : Y → X → ℂ) (N : Y → ℝ)
    (F G : X → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : Measurable u) (hv : ∀ y, Measurable (v y)) (hN : ∀ y, 0 ≤ N y)
    (hF : Measurable F) (hG : Measurable G) (hF₀ : ∀ x, 0 ≤ F x) (hG₀ : ∀ x, 0 ≤ G x)
    (hm : ∀ᶠ i in l, Measurable (K i))
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖K i x‖ ≤ B * (F x * G x))
    (hfin : (∫⁻ x, ENNReal.ofReal (F x ^ (2 : ℕ)) * ‖u x‖ₑ ^ (2 : ℕ) ∂μ) ≠ ⊤)
    (hout : ∀ y, (∫⁻ x, ENNReal.ofReal (G x ^ (2 : ℕ)) * ‖v y x‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (C ^ 2 * N y ^ 2))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => K i x) l (𝓝 0)) :
    ∃ r : I → ℝ, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, 0 ≤ r i ∧ ∀ y,
      ‖∫ x, conj (v y x) * K i x * u x ∂μ‖ ≤ r i * N y := by
  let f (x : X) := (F x : ℂ) * u x
  let g (y : Y) (x : X) := (G x : ℂ) * v y x
  let w (x : X) := (F x * G x : ℝ)
  let J (i : I) (x : X) := K i x / (w x : ℂ)
  let H (_ : X) := ENNReal.ofReal B
  have hf : Measurable f := (Complex.continuous_ofReal.measurable.comp hF).mul hu
  have hg (y : Y) : Measurable (g y) :=
    (Complex.continuous_ofReal.measurable.comp hG).mul (hv y)
  have hJm : ∀ᶠ i in l, Measurable (J i) :=
    hm.mono fun i hi => hi.div (Complex.continuous_ofReal.measurable.comp (hF.mul hG))
  have hJd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖J i x‖ₑ ≤ H x := hd.mono fun i hi =>
    hi.mono fun x hx => by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      change ‖K i x / (w x : ℂ)‖ ≤ B
      by_cases he : w x = 0
      · simpa only [he, Complex.ofReal_zero, div_zero, norm_zero] using hB
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hF₀ x) (hG₀ x))]
      exact (div_le_iff₀ (lt_of_le_of_ne (mul_nonneg (hF₀ x) (hG₀ x)) (Ne.symm he))).mpr hx
  have hJl : ∀ᵐ x ∂μ, Tendsto (fun i => J i x) l (𝓝 0) :=
    hlim.mono fun x hx => by simpa only [J, zero_div] using hx.div_const (w x : ℂ)
  have hsq (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
      ‖(t : ℂ) * z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (t ^ (2 : ℕ)) * ‖z‖ₑ ^ (2 : ℕ) := by
    rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht,
      ENNReal.ofReal_pow ht]
  have hf₂ : (∫⁻ x, H x * ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ≠ ⊤ := by
    simp_rw [H, f, hsq _ (hF₀ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hBroot : 0 ≤ Real.sqrt B * C := mul_nonneg (Real.sqrt_nonneg _) hC
  have hg₂ (y : Y) : (∫⁻ x, H x * ‖g y x‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal ((Real.sqrt B * C)^2 * N y^2) := by
    simp_rw [H, g, hsq _ (hG₀ _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [mul_pow, Real.sq_sqrt hB, mul_assoc, ENNReal.ofReal_mul hB]
    exact mul_le_mul' le_rfl (hout y)
  obtain ⟨r,hr,hform⟩ := exists_schurFormError_of_dominated f g N (Real.sqrt B * C)
    hf hg hN hBroot hJm hJd hf₂ hg₂ hJl
  refine ⟨r,hr,?_⟩
  filter_upwards [hform,hd] with i hi hdi
  refine ⟨hi.1, fun y => ?_⟩
  have he : (fun x => conj (g y x) * J i x * f x) =ᵐ[μ]
      fun x => conj (v y x) * K i x * u x := by
    filter_upwards [hdi] with x hx
    by_cases he : w x = 0
    · have hk : K i x = 0 := norm_le_zero_iff.mp (by simpa only [← show w x = F x * G x from rfl,
        he, mul_zero] using hx)
      simp only [J, hk, zero_div, mul_zero, zero_mul]
    have hw : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
    simp only [f, g, J, map_mul, Complex.conj_ofReal]
    calc
      _ = (K i x / (w x : ℂ)) * (w x : ℂ) * (conj (v y x) * u x) := by
        unfold w
        push_cast
        ring
      _ = _ := by rw [div_mul_cancel₀ _ hw]; ring
  rw [← integral_congr_ae he]
  exact hi.2 y

end QG.Scalar.Scattering
