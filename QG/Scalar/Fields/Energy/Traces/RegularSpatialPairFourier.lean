import QG.ScalarModel.Amplitudes
import QG.Boson.TripleBound
import QG.Geometry.Constraints.SignMultiplier
import QG.Recognition.Tests

/-! Momentum fibre contraction and the exact angular Fourier normalization. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped FourierTransform ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Recognition

private theorem regularIntegralMul_le_sqrt {Y : Type*} [MeasurableSpace Y] {σ : Measure Y}
    {f g : Y → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ)
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, f y * g y ∂σ) ≤ Real.sqrt (∫ y, f y ^ 2 ∂σ) *
      Real.sqrt (∫ y, g y ^ 2 ∂σ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hf₀) (ae_of_all _ hg₀) (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

section Contraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

/-- Cauchy–Schwarz in the removed fibre, uniformly in all untouched coordinates. -/
theorem regularPairFibre_contract {K u : X × Y → ℂ}
    (hK : AEStronglyMeasurable K (μ.prod ν)) (hu : MemLp u 2 (μ.prod ν))
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 ν ∧
      (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) ≤ C ^ 2) :
    MemLp (fun x => ∫ y, K (x, y) * u (x, y) ∂ν) 2 μ ∧
      (∫ x, ‖∫ y, K (x, y) * u (x, y) ∂ν‖ ^ 2 ∂μ) ≤
        C ^ 2 * (∫ p, ‖u p‖ ^ 2 ∂μ.prod ν) := by
  let v (x : X) := ∫ y, ‖u (x, y)‖ ^ 2 ∂ν
  let F (p : X × Y) := K p * u p
  have hF : AEStronglyMeasurable F (μ.prod ν) := hK.mul hu.aestronglyMeasurable
  have huI := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hurows : ∀ᵐ x ∂μ, MemLp (fun y => u (x, y)) 2 ν := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_left, huI.prod_right_ae] with x hm hI
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hI
  have hle : ∀ᵐ x ∂μ, ‖∫ y, F (x, y) ∂ν‖ ^ 2 ≤ C ^ 2 * v x := by
    filter_upwards [hrow, hurows] with x hx hux
    have hpoint := regularIntegralMul_le_sqrt hx.1.norm hux.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)
    have hnorm := (norm_integral_le_integral_norm (fun y => F (x, y))).trans (by
      simpa only [F, norm_mul] using hpoint)
    have hcut : Real.sqrt (∫ y, ‖K (x, y)‖ ^ 2 ∂ν) ≤ C :=
      (Real.sqrt_le_iff).mpr ⟨hC, hx.2⟩
    have he := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
      (mul_le_mul_of_nonneg_right hcut (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he
  have hU := huI.integral_prod_left.const_mul (C ^ 2)
  have hInt : Integrable (fun x => ‖∫ y, F (x, y) ∂ν‖ ^ 2) μ :=
    hU.mono' (hF.integral_prod_right'.norm.pow 2) (hle.mono fun x hx => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hF.integral_prod_right').mpr hInt, ?_⟩
  calc
    _ ≤ ∫ x, C ^ 2 * v x ∂μ := integral_mono_ae hInt hU hle
    _ = _ := by rw [integral_const_mul, integral_prod _ huI]

end Contraction

/-- The raw angular Fourier integral uses a negative momentum phase and no
normalizing prefactor. -/
def regularRemovedFourier (f : Space3 → ℂ) (y : Space3) : ℂ :=
  ∫ k : Space3, cis (-⟪k, y⟫_ℝ) * f k

private theorem regularRemovedFourier_eq (f : Space3 → ℂ) (y : Space3) :
    regularRemovedFourier f y = 𝓕⁻ f ((2 * Real.pi)⁻¹ • (-y)) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [regularRemovedFourier, Real.fourierInv_eq']
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only
    rw [real_inner_smul_right, inner_neg_right, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
    simp [cis, smul_eq_mul, mul_comm Complex.I]

/-- Plancherel for the unnormalized angular transform of one removed total
momentum in spatial dimension three. -/
theorem regularRemovedFourier_plancherel {f : Space3 → ℂ} (hf₁ : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    MemLp (regularRemovedFourier f) 2 volume ∧
      (∫ y, ‖regularRemovedFourier f y‖ ^ 2) =
        (2 * Real.pi) ^ 3 * (∫ k, ‖f k‖ ^ 2) := by
  let F := hf₂.toLp f
  let G := (Lp.fourierTransformₗᵢ Space3 ℂ).symm F
  have hπ : 0 < 2 * Real.pi := by positivity
  have hG : (𝓕⁻ f) =ᵐ[volume] (G : Space3 → ℂ) := QG.Geometry.fourierInv_ae_eq_Lp hf₁ hf₂
  have hNeg : MeasurePreserving (fun y : Space3 => -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hQ := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hπ.ne')).comp hNeg.quasiMeasurePreserving
  have hEq : regularRemovedFourier f =ᵐ[volume] fun y => G ((2 * Real.pi)⁻¹ • (-y)) := by
    exact (hQ.ae hG).mono fun y hy => (regularRemovedFourier_eq f y).trans hy
  have hM := (Lp.memLp G).aestronglyMeasurable.comp_quasiMeasurePreserving hQ
  have hI := ((Lp.memLp G).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).comp_smul
    (inv_ne_zero hπ.ne')
  refine ⟨((memLp_two_iff_integrable_sq_norm hM).mpr
    (hNeg.integrable_comp_of_integrable hI)).ae_eq hEq.symm, ?_⟩
  have hnorm : (∫ y, ‖G y‖ ^ 2) = ∫ k, ‖f k‖ ^ 2 := by
    have h₀ := sqNorm (Lp.memLp G)
    rw [sqRepEq (Lp.memLp G), Lp.toLp_coeFn] at h₀
    have h₁ := sqNorm hf₂
    rw [sqRepEq hf₂] at h₁
    exact h₀.symm.trans (((Lp.fourierTransformₗᵢ Space3 ℂ).symm.norm_map F ▸ rfl : ‖G‖ ^ 2 = ‖F‖ ^ 2).trans h₁)
  calc
    _ = ∫ y, ‖G ((2 * Real.pi)⁻¹ • (-y))‖ ^ 2 :=
      integral_congr_ae (hEq.mono fun _ hy => by rw [hy])
    _ = ∫ y, ‖G ((2 * Real.pi)⁻¹ • y)‖ ^ 2 :=
      integral_neg_eq_self (fun y => ‖G ((2 * Real.pi)⁻¹ • y)‖ ^ 2) volume
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖G y‖ ^ 2) hπ.le,
        finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, hnorm]

end QG.Scalar.Fields
