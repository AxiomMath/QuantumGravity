import QG.Scalar.Integration.Calibration.CutWeylEnergyPolynomial
import QG.Scalar.Geometry.Normalization.RecenterWeighted

/-! Weighted bounds on the actual coherent drift of the cut Weyl. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition QG.Scalar.Geometry
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private shearRiesz_pointwise from QG.Scalar.Geometry.Normalization.RecenterWeighted

private theorem weighted_amp_add (w : Space3 → ℝ) (f g : Amp) :
    weightAmp w (f + g) = weightAmp w f + weightAmp w g := by
  funext k
  exact smul_add _ _ _

private theorem normAmp_add_bound {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f + g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

/-- The actual Riesz drift has every label weight and costs at most the
square of the original amplitude norm, uniformly in the label. -/
theorem cutWeyl_drift_weightedBudget {c : Constants} (E : Shear c) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      let a := configuration ((E.form (shift g)).drift (-1 / c.hbar))
      Amplitude (weightAmp (labelWeight m) a) ∧
        normAmp (weightAmp (labelWeight m) a) ≤ C * normAmp g ^ 2 := by
  obtain ⟨D, hD, hPoint⟩ := shearRiesz_pointwise.{0} E
  let M (k : Space3) := labelWeight m k * whiteLegMajorant E.cut.first k
  let Z := (Fintype.card Component : ℝ) * ∫ k, M k ^ 2
  let τ : ℝ := -1 / c.hbar
  have hτ : 0 ≤ |(-τ) * 3| := abs_nonneg _
  have hZ : 0 ≤ Z := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hMem : MemLp M 2 volume := whiteLegMajorant_weight_memLp E.cut.first m
  have hInt : Integrable (fun k => M k ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hMem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine ⟨1 + 4 * D * |(-τ) * 3| * √Z, by positivity, ?_⟩
  intro g hg a
  let u := shift g
  let P := E.form u
  let w := P.drift τ
  let b : Unit → ℝ := fun _ => (-τ) * 3
  let dirs : Unit → realFrameSpace := fun _ => u
  have hw (d : realFrameSpace) : ⟪w, d⟫_ℝ = ∑ i, b i * E.A (dirs i) (dirs i) d := by
    let v : realFrameSpace := riesz P.L
    change ⟪(-τ) • v, d⟫_ℝ = _
    have hv : ⟪v, d⟫_ℝ = P.L d := riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) d
    calc
      _ = (-τ) * ⟪v, d⟫_ℝ := real_inner_smul_left v d (-τ)
      _ = _ := by rw [hv, E.form_L]; simp [b, dirs, mul_assoc]
  have hWeight : Amplitude (weightAmp (labelWeight m) a) :=
    weighted_shearRiesz_configuration E b dirs w hw m
  refine ⟨hWeight, ?_⟩
  let f := weightAmp (labelWeight m) a
  let P₀ := D * |(-τ) * 3| * ‖u‖ ^ 2
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hPt : ∀ᵐ k ∂volume, ∀ i : Component, ‖a k i‖ ≤ P₀ * whiteLegMajorant E.cut.first k := by
    filter_upwards [hPoint b dirs w hw] with k hk i
    simpa only [a, b, dirs, Fintype.sum_unique, P₀, ← mul_assoc] using hk i
  have hBound (i : Component) : ∫ k, ‖f k i‖ ^ 2 ≤ P₀ ^ 2 * ∫ k, M k ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (sqInt (hWeight.1 i)) (hInt.const_mul _) ?_
    filter_upwards [hPt] with k hk
    have hW : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
    have he : ‖f k i‖ ≤ P₀ * M k := by
      simp only [f, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hW]
      exact (mul_le_mul_of_nonneg_left (hk i) hW).trans_eq (by dsimp only [M]; ring)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  have hPair : (pairAmp f f).re = ∑ i : Component, ∫ k, ‖f k i‖ ^ 2 := by
    change RCLike.re (∫ k, ∑ i, conj (f k i) * f k i) = _
    rw [← integral_re (amplitude_integrable hWeight hWeight)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
    exact integral_finsetSum _ fun i _ => sqInt (hWeight.1 i)
  change normAmp f ≤ _
  rw [normAmp, hPair]
  calc
    _ ≤ Real.sqrt (∑ _ : Component, P₀ ^ 2 * ∫ k, M k ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hBound i)
    _ = Real.sqrt (P₀ ^ 2 * Z) := by
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Z]
      ring
    _ = P₀ * √Z := by rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq hP₀]
    _ ≤ (4 * D * |(-τ) * 3| * √Z) * normAmp g ^ 2 := by
      have hShift := pow_le_pow_left₀ (norm_nonneg _) (shift_bound hg) 2
      rw [mul_pow] at hShift
      dsimp only [P₀]
      calc
        _ ≤ (D * |(-τ) * 3| * (2 ^ 2 * normAmp g ^ 2)) * √Z := by gcongr
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

/-- The exact ordinary label in the cut Weyl has the original label's weighted
norm plus the quadratic price of its coherent drift. -/
theorem cutWeylOrdinaryLabel_weightedBudget {c : Constants} (E : Shear c) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight m) g) →
      Amplitude (weightAmp (labelWeight m) (cutWeylOrdinaryLabel E g)) ∧
        normAmp (weightAmp (labelWeight m) (cutWeylOrdinaryLabel E g)) ≤
          normAmp (weightAmp (labelWeight m) g) + C * normAmp g ^ 2 := by
  obtain ⟨C, hC, hDrift⟩ := cutWeyl_drift_weightedBudget E m
  refine ⟨C, hC, fun {g} hg hWeight => ?_⟩
  obtain ⟨hw, hNorm⟩ := hDrift hg
  rw [cutWeylOrdinaryLabel, weighted_amp_add]
  exact ⟨amplitude_add hWeight hw, (normAmp_add_bound hWeight hw).trans (add_le_add_right hNorm _)⟩

end QG.Scalar.Integration
