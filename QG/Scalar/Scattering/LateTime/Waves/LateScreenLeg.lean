import QG.Scalar.Scattering.LateTime.Waves.LateOpeningTest
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
import QG.Boson.TensorTests

/-! Regular single amplitudes from scalar cutoffs and Cartesian screen coordinates. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests

open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen

private theorem lateScreenLeg_screen_lip {B δ : ℝ} (hB : 0 ≤ B)
    (hDeriv : ∀ j i : Component, ∀ q : Space3, q ≠ 0 →
      ‖q‖ * ‖fderiv ℝ (fun k => screenCoordinate j k i) q‖ ≤ B)
    (hδ : 0 < δ) (j i : Component) (x y : Space3) (hx : δ ≤ ‖x‖) :
    ‖screenCoordinate j x i - screenCoordinate j y i‖ ≤ ((4 + 2*B)/δ) * ‖x-y‖ := by
  by_cases hd : ‖x-y‖ ≤ δ/2
  · let Q := Metric.closedBall x (δ/2)
    have hRadius (z : Space3) (hz : z ∈ Q) : δ/2 ≤ ‖z‖ := by
      have hDist : ‖x-z‖ ≤ δ/2 := by
        simpa only [Q, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev z x] using hz
      linarith only [norm_sub_norm_le x z, hDist, hx]
    have hNonzero (z : Space3) (hz : z ∈ Q) : z ≠ 0 :=
      norm_pos_iff.mp ((half_pos hδ).trans_le (hRadius z hz))
    have hBound (z : Space3) (hz : z ∈ Q) :
        ‖fderiv ℝ (fun q => screenCoordinate j q i) z‖ ≤ (2*B)/δ := by
      apply (le_div_iff₀ hδ).mpr
      calc
        _ = 2 * ((δ/2) * ‖fderiv ℝ (fun q => screenCoordinate j q i) z‖) := by ring
        _ ≤ 2 * (‖z‖ * ‖fderiv ℝ (fun q => screenCoordinate j q i) z‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRadius z hz) (norm_nonneg _))
            (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hDeriv j i z (hNonzero z hz)) (by norm_num)
    have hY : y ∈ Q := by
      simpa only [Q, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y x] using hd
    have hX : x ∈ Q := Metric.mem_closedBall_self (half_pos hδ).le
    refine ((convex_closedBall x (δ/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (contDiffAt_screenCoordinate j i (hNonzero z hz)).differentiableAt (by simp))
      hBound hY hX).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hδ.le) (norm_nonneg _)
  · have hFar : 2 ≤ (4/δ) * ‖x-y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith only [lt_of_not_ge hd]
    calc
      _ ≤ ‖screenCoordinate j x i‖ + ‖screenCoordinate j y i‖ := norm_sub_le _ _
      _ ≤ 2 := (add_le_add (screenCoordinate_norm_le x j i)
        (screenCoordinate_norm_le y j i)).trans_eq (by norm_num)
      _ ≤ _ := hFar.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hδ.le) (norm_nonneg _))

/-- A Lipschitz cutoff on an annulus gives a valid screen amplitude with
a first-order cost at the inner radius and a uniform L² bound. -/
theorem late_screen_leg :
    ∃ C ≥ (0 : ℝ), ∀ {δ D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ (j : Component) (χ : Space3 → ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x y, |χ x - χ y| ≤ D*‖x-y‖) →
      (∀ x, χ x ≠ 0 → ‖x‖ ∈ Icc δ 1) →
      let g : Amp := fun q => (χ q : ℂ) • screenCoordinate j q
      LateLeg g δ (C*(D+1)/δ) ∧ normAmp g ≤ C := by
  obtain ⟨B, hB, hDeriv⟩ := QG.Scalar.Geometry.radialMeshScreen_weighted_fderiv_bound
  let L := 4 + 2*B
  let U := Metric.closedBall (0 : Space3) 1
  let N := (Fintype.card Component : ℝ)
  let W := (volume : Measure Space3).real U * N
  have hL : 0 ≤ L := by positivity
  let C := 1 + L + Real.sqrt W
  have hCL : 1 + L ≤ C := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hC : 1 ≤ C := (le_add_of_nonneg_right hL).trans hCL
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro δ D hδ hD j χ hχ hχLip hSupport g
  have hPrice : D + L/δ ≤ C*(D+1)/δ := (le_div_iff₀ hδ.1).mpr (by
    calc
      _ = D*δ + L := by field_simp [hδ.1.ne']
      _ ≤ D + L := add_le_add (mul_le_of_le_one_right hD hδ.2) le_rfl
      _ ≤ (1+L)*(D+1) := by nlinarith only [mul_nonneg hL hD]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCL (by positivity))
  have hOne : 1 ≤ C*(D+1)/δ := (le_div_iff₀ hδ.1).mpr (by
    exact (one_mul δ).trans_le (hδ.2.trans
      (hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith)))))
  have hSize (x : Space3) (i : Component) : ‖g x i‖ ≤ 1 := by
    change ‖(χ x : ℂ) * screenCoordinate j x i‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ x).1]
    exact (mul_le_mul (hχ x).2 (screenCoordinate_norm_le x j i) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hLip (i : Component) (x y : Space3) : ‖g x i - g y i‖ ≤ (D + L/δ)*‖x-y‖ := by
    let f := fun q => screenCoordinate j q i
    have hNear : χ x * ‖f x - f y‖ ≤ (L/δ)*‖x-y‖ := by
      by_cases hx : χ x = 0
      · rw [hx, zero_mul]
        positivity [hδ.1]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2).trans
          (lateScreenLeg_screen_lip hB hDeriv hδ.1 j i x y (hSupport x hx).1)
    change ‖(χ x : ℂ) * f x - (χ y : ℂ) * f y‖ ≤ _
    rw [show (χ x : ℂ) * f x - (χ y : ℂ) * f y =
      (χ x : ℂ) * (f x - f y) + ((χ x : ℂ) - (χ y : ℂ)) * f y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hχ x).1, Real.norm_eq_abs, add_mul]
    rw [add_comm (D * ‖x-y‖)]
    exact add_le_add hNear
      ((mul_le_of_le_one_right (abs_nonneg _) (screenCoordinate_norm_le y j i)).trans (hχLip x y))
  have hOutside (x : Space3) (hx : x ∉ U) (i : Component) : g x i = 0 := by
    have hz : χ x = 0 := by
      by_contra hn
      exact hx (mem_closedBall_zero_iff.mpr (hSupport x hn).2)
    change (χ x : ℂ) * screenCoordinate j x i = 0
    simp only [hz, Complex.ofReal_zero, zero_mul]
  have hMem (i : Component) : MemLp (fun k => g k i) 2 volume := by
    have hCont : Continuous (fun k => g k i) := by
      have hLipschitz : LipschitzWith ⟨D+L/δ, by positivity [hδ.1]⟩ (fun k => g k i) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [dist_eq_norm, dist_eq_norm]
        exact hLip i x y
      exact hLipschitz.continuous
    exact hCont.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 1) fun k hk => hOutside k hk i)
  have hValid : Amplitude g := ⟨hMem, Eventually.of_forall fun k =>
    screen_smul _ (screenCoordinate_screen j k)⟩
  refine ⟨⟨hValid, fun i => ⟨fun k => (hSize k i).trans hOne, ?_, ?_⟩⟩, ?_⟩
  · intro x y
    exact (hLip i x y).trans (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _))
  · intro k hk
    have hz : χ k = 0 := by
      by_contra hn
      exact hk.not_ge (hSupport k hn).1
    change (χ k : ℂ) * screenCoordinate j k i = 0
    simp only [hz, Complex.ofReal_zero, zero_mul]
  · have hInt : Integrable (fun k => ∑ i : Component, ‖g k i‖^2) volume :=
      integrable_finsetSum _ (fun i _ => (hMem i).integrable_norm_pow (by decide))
    have hZero : ∀ᵐ k ∂volume, k ∉ U → (∑ i : Component, ‖g k i‖^2) = 0 :=
      Eventually.of_forall fun k hk => by simp only [hOutside k hk, norm_zero, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
    have hSq : (∫ k, ∑ i : Component, ‖g k i‖^2) ≤ W := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hZero]
      calc
        _ ≤ ∫ _ in U, N ∂volume := by
          apply integral_mono_ae hInt.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
          refine Eventually.of_forall fun k => ?_
          calc
            _ ≤ ∑ _i : Component, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              (pow_le_pow_left₀ (norm_nonneg _) (hSize k i) 2).trans_eq (one_pow _)
            _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N]
        _ = W := by rw [setIntegral_const, smul_eq_mul]
    have hNorm : normAmp g = Real.sqrt (∫ k, ∑ i : Component, ‖g k i‖^2) := by
      simp only [normAmp, pairAmp, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        integral_complex_ofReal, Complex.ofReal_re]
    rw [hNorm]
    exact (Real.sqrt_le_sqrt hSq).trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1+L))

end QG.Scalar.Scattering
