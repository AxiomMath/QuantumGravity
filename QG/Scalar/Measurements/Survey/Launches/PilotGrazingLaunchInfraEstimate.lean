import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchSpectrum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseSquareCut

/-! Compact-support Fourier bounds and the three-region inverse-square estimate. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory
open Filter MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace SchwartzMap

open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor frequencyScale from QG.Boson.Labels.Fourier
open private inverseSquare_integrableOn inverseSquare_integral from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingInverseSquareCut

set_option autoImplicit false
set_option maxHeartbeats 300000

private theorem launch_infra_fourier_bound (D : Set Space3) (hD : IsCompact D)
    (g : 𝓢(Space3, ℂ)) (hSupp : ∀ x ∉ D, g x = 0)
    (hUnit : (∫ x, ‖g x‖^2) ≤ 1) (k : Space3) :
    ‖faceFlatComplexFourier g k‖ ≤ ‖(fourierFactor : ℂ)‖ * Real.sqrt (volume.real D) := by
  let μ := (volume : Measure Space3).restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hLp : MemLp (⇑g) 2 μ := (g.memLp 2).restrict D
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun x => ‖g x‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 μ)) (by simpa using hLp.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at hCS
  rw [show μ.real univ = volume.real D from measureReal_restrict_apply_univ D] at hCS
  have hglobal : (∫ x in D, ‖g x‖^2) ≤ 1 :=
    (setIntegral_le_integral ((g.memLp 2 volume).integrable_norm_pow (by decide))
      (ae_of_all _ fun _ => sq_nonneg _)).trans hUnit
  have hRestrict : (∫ x, ‖g x‖) = ∫ x in D, ‖g x‖ := by
    rw [← integral_indicator hD.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        change ‖g x‖ = 0
        rw [hSupp x hx, norm_zero]
  have hNorm (x : Space3) :
      ‖Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * g x‖ = ‖g x‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
  rw [faceFlatComplexFourier_apply, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ x, ‖Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * g x‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ x in D, ‖g x‖ := by simp_rw [hNorm]; exact hRestrict
    _ ≤ _ := hCS.trans (by
      have hs := Real.sqrt_le_sqrt hglobal
      rw [Real.sqrt_one] at hs
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hs)

private theorem launch_infra_component {c l T B : ℝ} (hc : 0 < c)
    (hl : 1 ≤ l) (p : Space3) (hp : c ≤ ‖p‖)
    (f : Space3 → ℂ) (hf : MemLp f 2 volume)
    (hUnit : (∫ k, ‖f k‖^2) ≤ 1) (hBound : ∀ k, ‖f k‖ ≤ B)
    (hTail : (∫ k in {k : Space3 | c/2*l^2 ≤ ‖k-l^2 • p‖}, ‖f k‖^2) ≤
      (T*(l⁻¹)^6)^2) :
    Integrable (fun k => ‖k‖⁻¹ ^ 2 * ‖f k‖^2) ∧
      (∫ k, ‖k‖⁻¹ ^ 2 * ‖f k‖^2) ≤ (B^2*(4*Real.pi)+T^2+(c/2)⁻¹ ^ 2)*(l⁻¹)^4 := by
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let r := (l⁻¹)^4
  let s := c/2*l^2
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  let U := ball (0 : Space3) r
  let E : Set Space3 := {k | s ≤ ‖k-l^2 • p‖}
  have hE : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  let I (k : Space3) := U.indicator (fun x => ‖x‖⁻¹ ^ (2 : ℕ)) k
  let J (k : Space3) := E.indicator (fun x => ‖f x‖^2) k
  let W (k : Space3) := ‖k‖⁻¹ ^ 2 * ‖f k‖^2
  let M (k : Space3) := B^2 * I k + r⁻¹ ^ 2 * J k + s⁻¹ ^ 2 * ‖f k‖^2
  have hI : Integrable I := (integrable_indicator_iff measurableSet_ball).2 inverseSquare_integrableOn
  have hF := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hJ : Integrable J := hF.indicator hE
  have hM : Integrable M :=
    ((hI.const_mul _).fun_add (hJ.const_mul _)).fun_add (hF.const_mul _)
  have hI₀ (k : Space3) : 0 ≤ I k := indicator_nonneg (fun _ _ => sq_nonneg _) k
  have hJ₀ (k : Space3) : 0 ≤ J k := indicator_nonneg (fun _ _ => sq_nonneg _) k
  have hMid (k : Space3) (hk : ‖k‖ < s) : k ∈ E := by
    have hRadius : s+s ≤ ‖l^2 • p‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
      dsimp [s]
      nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg l)]
    have hTriangle : ‖l^2 • p‖ ≤ ‖k‖ + ‖k-l^2 • p‖ := by
      calc
        _ = ‖(l^2 • p-k)+k‖ := by rw [sub_add_cancel]
        _ ≤ ‖l^2 • p-k‖ + ‖k‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev (l^2 • p) k, add_comm]
    change s ≤ ‖k-l^2 • p‖
    linarith only [hk, hRadius, hTriangle]
  have hDom (k : Space3) : W k ≤ M k := by
    by_cases hk : k ∈ U
    · have he : I k = ‖k‖⁻¹ ^ 2 := indicator_of_mem hk _
      have hfB := pow_le_pow_left₀ (norm_nonneg _) (hBound k) 2
      calc
        _ ≤ B^2 * I k := by
          rw [he, mul_comm (B^2)]
          exact mul_le_mul_of_nonneg_left hfB (sq_nonneg _)
        _ ≤ _ := by
          dsimp only [M]
          have h := mul_nonneg (sq_nonneg r⁻¹) (hJ₀ k)
          exact (le_add_of_nonneg_right h).trans
            (le_add_of_nonneg_right (mul_nonneg (sq_nonneg s⁻¹) (sq_nonneg ‖f k‖)))
    · by_cases hks : ‖k‖ < s
      · have he : J k = ‖f k‖^2 := indicator_of_mem (hMid k hks) _
        have hkr : r ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
        calc
          _ ≤ r⁻¹ ^ 2 * J k := by
            rw [he]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hr hkr) 2) (sq_nonneg _)
          _ ≤ _ := by
            dsimp only [M]
            exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg B) (hI₀ k))).trans
              (le_add_of_nonneg_right (mul_nonneg (sq_nonneg s⁻¹) (sq_nonneg ‖f k‖)))
      · calc
          _ ≤ s⁻¹ ^ 2 * ‖f k‖^2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hs (le_of_not_gt hks)) 2)
            (sq_nonneg _)
          _ ≤ _ := by
            dsimp only [M]
            exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (sq_nonneg B) (hI₀ k))
              (mul_nonneg (sq_nonneg r⁻¹) (hJ₀ k)))
  have hW : Integrable W := hM.mono' (by
    dsimp [W]
    exact (continuous_norm.measurable.inv.pow_const 2).aestronglyMeasurable.mul
      (hf.norm.aestronglyMeasurable.pow 2)) (ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hDom k)
  refine ⟨hW, (integral_mono hW hM hDom).trans ?_⟩
  have hEqM : (∫ k, M k) =
      B^2*(4*Real.pi*r) + r⁻¹ ^ 2 * (∫ k in E, ‖f k‖^2) + s⁻¹ ^ 2 * (∫ k, ‖f k‖^2) := by
    dsimp only [M]
    rw [integral_add ((hI.const_mul _).fun_add (hJ.const_mul _)) (hF.const_mul _),
      integral_add (hI.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, show (∫ k, I k) = 4*Real.pi*r by
        change (∫ k, U.indicator (fun x => ‖x‖⁻¹ ^ (2 : ℕ)) k) = _
        rw [integral_indicator measurableSet_ball, inverseSquare_integral hr.le],
      show (∫ k, J k) = _ by exact integral_indicator hE]
  rw [hEqM]
  calc
    _ ≤ B^2*(4*Real.pi*r) + r⁻¹ ^ 2 * (T*(l⁻¹)^6)^2 + s⁻¹ ^ 2 * 1 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hUnit (sq_nonneg _))
    _ = _ := by
      have hc₂ : (c/2 : ℝ) ≠ 0 := (half_pos hc).ne'
      dsimp only [r, s]
      field_simp [hl₀.ne', hc₂, hc.ne']

end QG.Scalar.Measurements.Stations
