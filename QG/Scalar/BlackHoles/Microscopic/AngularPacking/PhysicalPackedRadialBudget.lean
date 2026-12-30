import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

/-! Bessel's inequality on the original positive-frequency radial measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Canonical
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPackedRadialBudget

open PhysicalPackedCoefficientSynthesis (keyIntegral keyIntegral_memLp recoilKey)
open private positiveMeasure guarded guarded_memLp reorderRecoil_preserving frameMomentum
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open QG.Scalar.Records.RotorFubini (ae_memLp_fibreSection)
open QG.Canonical.BH.IdleLaw (Opening)

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

private def keyed {A : Type*} [MeasurableSpace A] {μ : Measure A} {a : A → ℂ} (ha : MemLp a 2 μ) (u : E) : Lp E 2 μ :=
  (ha.smul (memLp_top_const u)).toLp (a • fun _ => u)

omit [CompleteSpace E] in
private theorem keyed_ae {A : Type*} [MeasurableSpace A] {μ : Measure A} {a : A → ℂ} (ha : MemLp a 2 μ) (u : E) :
    ⇑(keyed ha u) =ᵐ[μ] fun η => a η • u :=
  (ha.smul (memLp_top_const u)).coeFn_toLp

omit [CompleteSpace E] in
private theorem keyed_inner {A : Type*} [MeasurableSpace A] {μ : Measure A} {a b : A → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) (u v : E) :
    ⟪keyed ha v,keyed hb u⟫_ℂ =
      (∫ η, conj (a η) * b η ∂μ) * ⟪v,u⟫_ℂ := by
  rw [L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [keyed_ae ha v, keyed_ae hb u] with η h₁ h₂
  rw [h₁, h₂, inner_smul_left, inner_smul_right, mul_assoc]

private theorem keyed_probe {f : ℝ → E} (hf : MemLp f 2 positiveMeasure)
    {a : Wave} (ha : MemLp a 2 positiveMeasure) (u : E) :
    ⟪keyed ha u,hf.toLp f⟫_ℂ = ⟪u,keyIntegral a f⟫_ℂ := by
  rw [PhysicalPackedCoefficientSynthesis.keyIntegral_probe ha hf, L2.inner_def, waveGram]
  apply integral_congr_ae
  filter_upwards [keyed_ae ha u, hf.coeFn_toLp] with η h₁ h₂
  rw [h₁, h₂, inner_smul_left]

omit [CompleteSpace E] in
private theorem norm_keyed_sum_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (a : ι → A → ℂ) (ha : ∀ j, MemLp (a j) 2 μ)
    (hGram : ∀ j k, (∫ q, conj (a j q) * a k q ∂μ) = if j = k then 1 else 0)
    (u : ι → E) :
    ‖∑ j, keyed (ha j) (u j)‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  let T (j : ι) : Lp E 2 μ := keyed (ha j) (u j)
  change ‖∑ j, T j‖ ^ 2 = _
  have hT (j k : ι) : ⟪T j,T k⟫_ℂ = if j = k then ⟪u j,u k⟫_ℂ else 0 := by
    change ⟪keyed (ha j) (u j),keyed (ha k) (u k)⟫_ℂ = _
    rw [keyed_inner, hGram]
    split <;> simp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  simp only [sum_inner, inner_sum, hT, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u j)).symm

/-- The full finite key read costs one radial squared norm. -/
theorem keyIntegral_sum_sq_le (a : ι → Wave) (ha : ∀ j, MemLp (a j) 2 positiveMeasure)
    (hGram : ∀ j k, waveGram (a j) (a k) = if j = k then 1 else 0)
    {f : ℝ → E} (hf : MemLp f 2 positiveMeasure) :
    ∑ j, ‖keyIntegral (a j) f‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
  let u (j : ι) := keyIntegral (a j) f
  let T (j : ι) : Lp E 2 positiveMeasure := keyed (ha j) (u j)
  let W := ∑ j, T j
  have hn : ‖W‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := norm_keyed_sum_sq a ha hGram _
  have hp : (⟪W,hf.toLp f⟫_ℂ).re = ∑ j, ‖u j‖ ^ 2 := by
    rw [show W = ∑ j, T j by rfl, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (⟪keyed (ha j) (u j),hf.toLp f⟫_ℂ).re = _
    rw [keyed_probe hf (ha j)]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u j)).symm
  have h := norm_sub_sq (𝕜 := ℂ) W (hf.toLp f)
  rw [RCLike.re_to_complex, hp, hn] at h
  linarith only [h, sq_nonneg ‖W - hf.toLp f‖]

omit [CompleteSpace E] in
private theorem norm_toLp_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → E}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  have h (W : Lp E 2 μ) : ‖W‖ ^ 2 = ∫ q, ‖W q‖ ^ 2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  rw [h]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun v => ‖v‖ ^ 2))

/-- Integrating Bessel over the original external product measure. -/
theorem keyIntegral_norm_sum_sq_le {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    (a : ι → Wave) (ha : ∀ j, MemLp (a j) 2 positiveMeasure)
    (hGram : ∀ j k, waveGram (a j) (a k) = if j = k then 1 else 0)
    {F : A × ℝ → E} (hF : MemLp F 2 (μ.prod positiveMeasure)) :
    (∑ j, ‖(keyIntegral_memLp (ha j) hF).toLp
      (fun q => keyIntegral (a j) (fun η => F (q, η)))‖ ^ 2) ≤ ‖hF.toLp F‖ ^ 2 := by
  let U (j : ι) (q : A) := keyIntegral (a j) (fun η => F (q, η))
  have hU (j : ι) : MemLp (U j) 2 μ := keyIntegral_memLp (ha j) hF
  have hi := hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  simp_rw [norm_toLp_sq]
  rw [integral_prod _ hi, ← integral_finsetSum _ (fun j _ => (hU j).integrable_norm_pow (by decide))]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => (hU j).integrable_norm_pow (by decide))
    hi.integral_prod_left
  filter_upwards [ae_memLp_fibreSection hF] with q hq
  rw [← norm_toLp_sq hq]
  exact keyIntegral_sum_sq_le a ha hGram hq

end Radial


section Physical

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem guarded_norm_le (P : Opening B s)
    (R : Lp x.H.E 2 (P.frame.μ.prod (volume : Measure Four))) :
    let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
    ‖(guarded_memLp (s := s) (Lp.memLp R)).toLp (guarded s R)‖ ≤ ‖R‖ := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let μ := frameMomentum P.frame.μ
  let reorder (q : (Mat3 × Space3) × ℝ) : Mat3 × Four := (q.1.1,q.2,q.1.2)
  have hp : MeasurePreserving reorder (μ.prod (volume : Measure ℝ)) (P.frame.μ.prod volume) :=
    reorderRecoil_preserving P.frame.μ
  dsimp only
  rw [Lp.norm_toLp, Lp.norm_def R]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top R)
  calc
    _ ≤ eLpNorm (guarded s R) 2 (μ.prod (volume : Measure ℝ)) :=
      eLpNorm_mono_measure _ (Measure.prod_mono (le_refl μ) Measure.restrict_le_self)
    _ ≤ eLpNorm (R ∘ reorder) 2 (μ.prod (volume : Measure ℝ)) := by
      have hguard : AEStronglyMeasurable (guarded s R) (μ.prod (volume : Measure ℝ)) := by
        exact ((Lp.memLp R).comp_measurePreserving hp).aestronglyMeasurable.indicator
          (measurable_fst.snd.norm measurableSet_Iic)
      apply eLpNorm_mono hguard
      intro q
      by_cases h : ‖q.1.2‖ ≤ r s.1 ^ (3/4 : ℝ) <;> simp [guarded, h, reorder]
    _ = _ := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable R) hp

open PhysicalPackedCoefficientSynthesis (recoilKey_memLp)

/-- The total read of all retained keys is contractive on the actual
Haar and recoil product, including the positive-energy restriction and recoil cut. -/
theorem recoilKey_norm_sum_sq_le (P : Opening B s)
    (R : Lp x.H.E 2 (P.frame.μ.prod (volume : Measure Four)))
    (hk : ∀ j, MemLp (P.packed.key j) 2 positiveMeasure) :
    ∑ j, ‖(recoilKey_memLp P (Lp.memLp R) j (hk j)).toLp (recoilKey P R j)‖ ^ 2 ≤ ‖R‖ ^ 2 := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  exact (keyIntegral_norm_sum_sq_le P.packed.key hk (fun j k => by
    by_cases h : j = k <;> simp only [P.packed.unit, h, ite_true, ite_false])
    (guarded_memLp (s := s) (Lp.memLp R))).trans
    (pow_le_pow_left₀ (norm_nonneg _) (guarded_norm_le P R) 2)

end Physical

end QG.Scalar.Microscopic.PhysicalPackedRadialBudget
