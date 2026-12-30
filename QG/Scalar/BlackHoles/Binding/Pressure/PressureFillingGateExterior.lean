import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

/-! Separated spatial estimates for the full scalar-plus-TT frequency gate. -/

noncomputable section

open Filter FourierTransform MeasureTheory Set QG.ScalarModel
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding.PressureFillingGateExterior

open PressureFillingSemiclassical (Spatial exteriorProjection)
open PressureFillingWeylTraceRemainder (HasMomentumMultiplier fillingTT_gate
  fillingTT_gate_smooth_compact)
open private schwartzOp_eq_for_multiplier schwartzOp_separated schwartzOp
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private average from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylProduct

private def scaled {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    {R : ℝ} (hR : 0 < R) : 𝓢(Space3, ℂ) :=
  (hc.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))).toSchwartzMap
    (hm.comp (by
      change ContDiff ℝ ∞ (fun k : Space3 => R⁻¹ • k)
      exact contDiff_id.const_smul R⁻¹))

private theorem scaled_fourier {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) {R : ℝ} (hR : 0 < R) (z : Space3) :
    (𝓕 (scaled hm hc hR)) z = (R ^ 3 : ℝ) • (𝓕 m) (R • z) := by
  let f (k : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪k, R • z⟫_ℝ) * Complex.I) • m k
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  change (∫ k, Complex.exp (↑(-2 * Real.pi * ⟪k,z⟫_ℝ) * Complex.I) • m (R⁻¹ • k)) =
    (R ^ 3 : ℝ) • ∫ k, f k
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [finrank_euclideanSpace]
  rw [← show (∫ k, f (R⁻¹ • k)) = (R ^ 3 : ℝ) • ∫ k, f k by
    simpa only [hdim] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) f hR.le]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    have he : ⟪R⁻¹ • k, R • z⟫_ℝ = ⟪k,z⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
    simp only [f, he]

private theorem scaled_moment_tail {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (N : ℕ) :
    (∫ z in {z : Space3 | ρ ≤ ‖z‖}, ‖(𝓕 (scaled hm hc hR)) z‖) ≤
      ((ρ ^ N)⁻¹ * ∫ z, ‖z‖ ^ N * ‖(𝓕 m) z‖) * (R ^ N)⁻¹ := by
  let S := {z : Space3 | ρ ≤ ‖z‖}
  let v := hc.toSchwartzMap hm
  let g (z : Space3) := ‖z‖ ^ N * ‖(𝓕 v) z‖
  have hg : Integrable g volume := (𝓕 v).integrable_pow_mul volume N
  have hg₀ (z : Space3) : 0 ≤ g z := by dsimp [g]; positivity
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  let B := ((R * ρ) ^ N)⁻¹
  have hInt : Integrable (fun z => B * (R ^ 3 * g (R • z))) volume :=
    ((hg.comp_smul hR.ne').const_mul _).const_mul _
  have hEq : (∫ z, R ^ 3 * g (R • z)) = ∫ z, g z := by
    have hdim : Module.finrank ℝ Space3 = 3 := by simp [finrank_euclideanSpace]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ R (hR := hR.le),
      hdim, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  rw [← integral_indicator hS]
  calc
    _ ≤ ∫ z, B * (R ^ 3 * g (R • z)) := by
      refine integral_mono ((𝓕 (scaled hm hc hR)).integrable.norm.indicator hS) hInt ?_
      intro z
      change S.indicator _ z ≤ _
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, scaled_fourier hm hc hR, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsz : (R * ρ) ^ N ≤ ‖R • z‖ ^ N := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hR.le) N
        have hB : 0 < (R * ρ) ^ N := by positivity
        have he : 1 ≤ B * ‖R • z‖ ^ N := by
          dsimp [B]
          rw [inv_mul_eq_div, le_div_iff₀ hB, one_mul]
          exact hsz
        have hcoe : (𝓕 v) (R • z) = (𝓕 m) (R • z) := by
          rw [SchwartzMap.fourier_coe]
          rfl
        dsimp only [g]
        rw [hcoe]
        calc
          _ ≤ (B * ‖R • z‖ ^ N) * (R ^ 3 * ‖(𝓕 m) (R • z)‖) := by
            exact le_mul_of_one_le_left (by positivity) he
          _ = _ := by ring
      · rw [indicator_of_notMem hz]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hg₀ _))
    _ = _ := by
      rw [integral_const_mul, hEq]
      dsimp [B]
      have he : (∫ z, g z) = ∫ z, ‖z‖ ^ N * ‖(𝓕 m) z‖ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          dsimp only [g]
          rw [SchwartzMap.fourier_coe]
          rfl
      rw [he, mul_pow, mul_inv]
      ring

/-- An exact smooth compact Fourier multiplier leaks at every polynomial
rate between balls with a fixed positive radial separation. The bound is
uniform over all operators with that Fourier read. -/
theorem scaledMultiplier_separated {m : Space3 → ℂ} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) {b ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ G : Spatial →L[ℂ] Spatial, HasMomentumMultiplier m K G →
      ‖(exteriorProjection (b + ρ)).comp (G.comp
        (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤ C * (K ^ N)⁻¹ := by
  let D := (ρ ^ N)⁻¹ * ∫ z, ‖z‖ ^ N * ‖(𝓕 m) z‖
  have hD : 0 ≤ D := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  refine ⟨D * (2 * Real.pi) ^ N, by positivity, ?_⟩
  intro K hK G hG
  let R := K / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  have he : G = schwartzOp (scaled hm hc hR) := by
    apply schwartzOp_eq_for_multiplier
    intro u
    filter_upwards [hG u] with k hk
    rw [hk]
    change m ((K / (2 * Real.pi))⁻¹ • (k + (1 / 2 : ℝ) • (0 : Space3))) * _ =
      m (R⁻¹ • k) * _
    simp [R]
  rw [he]
  refine (schwartzOp_separated _).trans ((scaled_moment_tail hm hc hR hρ N).trans_eq ?_)
  change D * (R ^ N)⁻¹ = _
  dsimp [R]
  rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- All entries of the actual scalar-plus-TT gate have rapid spatial
leakage, with the same constant for all input and output components. -/
theorem fillingTT_gate_separated {α β d b ρ : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ (M : Component → Component → Spatial →L[ℂ] Spatial),
      (∀ i j, HasMomentumMultiplier (fun p => fillingTT_gate α β d p i j) K (M i j)) →
      ∀ i j, ‖(exteriorProjection (b + ρ)).comp ((M i j).comp
        (ContinuousLinearMap.id ℂ Spatial - exteriorProjection b))‖ ≤ C * (K ^ N)⁻¹ := by
  classical
  choose C hC hG using fun i j : Component =>
    scaledMultiplier_separated (fillingTT_gate_smooth_compact hα hβ hd i j).1
      (fillingTT_gate_smooth_compact hα hβ hd i j).2 (b := b) hρ N
  let D := ∑ i : Component, ∑ j : Component, C i j
  refine ⟨D, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j, ?_⟩
  intro K hK M hM i j
  have h₁ : C i j ≤ ∑ k, C i k :=
    Finset.single_le_sum (fun k _ => hC i k) (Finset.mem_univ j)
  have h₂ : (∑ k, C i k) ≤ D := Finset.single_le_sum
    (fun l _ => Finset.sum_nonneg fun k _ => hC l k) (Finset.mem_univ i)
  exact (hG i j K hK (M i j) (hM i j)).trans
    (mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity))

end QG.Scalar.Binding.PressureFillingGateExterior
