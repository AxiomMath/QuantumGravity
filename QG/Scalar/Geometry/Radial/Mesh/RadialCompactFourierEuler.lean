import QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

/-! A single Fourier Euler envelope on a compact set of continuation dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Geometry (partialD_continuous)
open QG.ScalarModel.BH (decay active r units)
open private norm_fderiv_le_sum from QG.Scalar.Geometry.Dirichlet.PerturbSobolev
open private velocity_contDiff_orders position_contDiff_orders
  from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private def radialDecayWeight (x : Space3) : ℝ := (ScalarModel.bracket x ^ 4)⁻¹

private theorem radialDecayWeight_integrable : Integrable radialDecayWeight := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (.of_forall fun x => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2), Real.rpow_two, radialDecayWeight, ScalarModel.bracket]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]

private theorem profile_fourier_euler_of_decay {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B)
    (h₀ : ∀ x, |f x| * ScalarModel.bracket x ^ 4 ≤ B)
    (h₁ : ∀ x i, |partialD f i x| * ScalarModel.bracket x ^ 5 ≤ B)
    {v : Space3} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    let F (u : ℝ) := 𝓕 (fun x => (f x : ℂ)) (u • v)
    let C := (B + 3 * B) * ∫ x, radialDecayWeight x
    ‖F r‖ ≤ C ∧ ∃ d, HasDerivAt F d r ∧ ‖r • d‖ ≤ C := by
  let g (x : Space3) : ℂ := f x
  have hSmooth : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hf
  have hBracket (x : Space3) : 0 < ScalarModel.bracket x := by unfold ScalarModel.bracket; positivity
  have hNorm (x : Space3) : ‖x‖ ≤ ScalarModel.bracket x := by
    unfold ScalarModel.bracket
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hOne (x : Space3) : 1 ≤ ScalarModel.bracket x := by
    unfold ScalarModel.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hFn (x : Space3) : ‖g x‖ ≤ B * radialDecayWeight x := by
    rw [Complex.norm_real, Real.norm_eq_abs, radialDecayWeight, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (hBracket x) _)).2 (h₀ x)
  have hDeriv (x : Space3) : ‖fderiv ℝ g x‖ ≤ 3 * B / ScalarModel.bracket x ^ 5 := by
    have hNormCast : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ f x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro z
      change ‖fderiv ℝ (Complex.ofRealCLM ∘ f) x z‖ ≤ _
      rw [fderiv_comp x Complex.ofRealCLM.differentiableAt (hf.differentiable one_ne_zero x),
        ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, Complex.norm_real]
      exact (fderiv ℝ f x).le_opNorm z
    calc
      _ ≤ ∑ i : Axis, ‖partialD f i x‖ := hNormCast.trans (norm_fderiv_le_sum f x)
      _ ≤ ∑ _ : Axis, B / ScalarModel.bracket x ^ 5 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact (le_div_iff₀ (pow_pos (hBracket x) _)).2 (h₁ x i)
      _ = _ := by simp [Axis]; ring
  have hD (x : Space3) : ‖fderiv ℝ g x‖ ≤ (3 * B) * radialDecayWeight x := by
    refine (hDeriv x).trans ?_
    rw [radialDecayWeight, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hBracket x) _)
      (pow_le_pow_right₀ (hOne x) (by decide))
  have hDW (x : Space3) : ‖x‖ * ‖fderiv ℝ g x‖ ≤ (3 * B) * radialDecayWeight x := by
    refine mul_le_mul (hNorm x) (hDeriv x) (norm_nonneg _) (hBracket x).le |>.trans_eq ?_
    rw [radialDecayWeight]
    field_simp [(hBracket x).ne']
  have hG := (radialDecayWeight_integrable.const_mul B).mono' hSmooth.continuous.aestronglyMeasurable
    (.of_forall hFn)
  have hDCont := hSmooth.continuous_fderiv one_ne_zero
  have hGDeriv := (radialDecayWeight_integrable.const_mul (3 * B)).mono'
    hDCont.aestronglyMeasurable (.of_forall hD)
  have hGWeighted : Integrable (fun x => ‖x‖ * ‖fderiv ℝ g x‖) :=
    (radialDecayWeight_integrable.const_mul (3 * B)).mono'
    (continuous_norm.mul hDCont.norm).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hDW x)
  have hFInt : (∫ x, ‖g x‖) ≤ B * ∫ x, radialDecayWeight x := by
    rw [← integral_const_mul]
    exact integral_mono hG.norm (radialDecayWeight_integrable.const_mul _) hFn
  have hDInt : (∫ x, ‖x‖ * ‖fderiv ℝ g x‖) ≤ (3 * B) * ∫ x, radialDecayWeight x := by
    rw [← integral_const_mul]
    exact integral_mono hGWeighted (radialDecayWeight_integrable.const_mul _) hDW
  have hSum : (∫ x, ‖g x‖) + (∫ x, ‖x‖ * ‖fderiv ℝ g x‖) ≤
      (B + 3 * B) * ∫ x, radialDecayWeight x := by
    rw [add_mul]
    exact add_le_add hFInt hDInt
  obtain ⟨d, hd, he⟩ := radial_fourier_euler_bound hG (hSmooth.differentiable one_ne_zero)
    hGDeriv hGWeighted v hv r hr
  refine ⟨?_, d, hd, he.trans hSum⟩
  exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans
    ((le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)).trans hSum)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The physical velocity and configuration gradient Fourier transforms
have one radial Euler bound at every date of a compact continuation set. -/
theorem continuation_compact_slice_fourier_euler_bound (A : Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (k : Option Axis) (v : Space3), ‖v‖ = 1 →
      ∀ r > (0 : ℝ),
        let f (x : Space3) : ℂ := sliceProfile (A.y t) k x
        ‖𝓕 f (r • v)‖ ≤ C ∧
          ∃ d, HasDerivAt (fun u : ℝ => 𝓕 f (u • v)) d r ∧ ‖r • d‖ ≤ C := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary K hK 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary K hK 1
  obtain ⟨_, _, B₂, h₂⟩ := A.stationary K hK 2
  let B := |B₀ 0| + |B₁ 0| + |B₂ 0|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hB₀ : B₀ 0 ≤ B := by dsimp only [B]; linarith [le_abs_self (B₀ 0), abs_nonneg (B₁ 0), abs_nonneg (B₂ 0)]
  have hB₁ : B₁ 0 ≤ B := by dsimp only [B]; linarith [le_abs_self (B₁ 0), abs_nonneg (B₀ 0), abs_nonneg (B₂ 0)]
  have hB₂ : B₂ 0 ≤ B := by dsimp only [B]; linarith [le_abs_self (B₂ 0), abs_nonneg (B₀ 0), abs_nonneg (B₁ 0)]
  refine ⟨(B + 3 * B) * ∫ x, radialDecayWeight x,
    mul_nonneg (by positivity) (integral_nonneg fun x => by unfold radialDecayWeight ScalarModel.bracket; positivity),
    fun t ht k v hv r hr => ?_⟩
  have hy : SmoothEnergy (A.y t) := (A.lift t).2.1
  have hAt₀ := (h₀ t ht).1
  have hAt₁ := (h₁ t ht).1
  have hAt₂ := (h₂ t ht).1
  have hF : ContDiff ℝ 1 (sliceProfile (A.y t) k) := by
    cases k with
    | none => exact velocity_contDiff_orders hy sc 1
    | some i =>
      change ContDiff ℝ 1 (fun x : Space3 => fderiv ℝ (position (A.y t) sc) x (axis i))
      exact ((position_contDiff_orders hy sc 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  apply profile_fourier_euler_of_decay hF hB _ _ hv hr
  · intro x
    cases k with
    | none =>
      exact (le_add_of_nonneg_left (by unfold ScalarModel.bracket; positivity :
        0 ≤ |position (A.y t) sc x| * ScalarModel.bracket x ^ 3)).trans
        ((hAt₀ x [] rfl).trans hB₀)
    | some i =>
      exact (le_add_of_nonneg_right (by unfold ScalarModel.bracket; positivity :
        0 ≤ |partialD (velocity (A.y t) sc) i x| * ScalarModel.bracket x ^ 5)).trans
        ((hAt₁ x [i] rfl).trans hB₁)
  · intro x i
    cases k with
    | none =>
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ |partialD (position (A.y t) sc) i x| * ScalarModel.bracket x ^ 4)).trans
        ((hAt₁ x [i] rfl).trans hB₁)
    | some j =>
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ |partialD (partialD (velocity (A.y t) sc) j) i x| *
        ScalarModel.bracket x ^ 6)).trans ((hAt₂ x [i,j] rfl).trans hB₂)

end QG.Scalar.Geometry
