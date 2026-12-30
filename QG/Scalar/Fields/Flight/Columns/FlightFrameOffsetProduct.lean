import QG.Scalar.Fields.Flight.Columns.FlightFrameOffset
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpectralIntegral

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

theorem flight_frame_offset_product {l : ℝ} (hl : 1 ≤ l) (p : Space3)
    {u d : Space3 → ℂ} (hu : Measurable u) (hd : Measurable d) (m : ℕ) :
    let h := fun q : Space3 => (1+‖q‖)^m * ‖d q‖
    let v := fun k => (flightFrameOffset l p k)^m • u k
    let P := radialAngularProductSpectrum d u
    let V := fun k => (flightFrameOffset l p k)^m • P k
    Integrable h → MemLp v 2 volume →
      Measurable P ∧ MemLp V 2 volume ∧
        lpNorm V 2 volume ≤ ‖radialAngularFactor‖ * lpNorm h 1 volume * lpNorm v 2 volume := by
  intro h v P V hi hv₂
  let w (k : Space3) := flightFrameOffset l p k
  have hW : Continuous w := by
    unfold w flightFrameOffset
    fun_prop
  have hW₀ (k : Space3) : 0 ≤ w k :=
    add_nonneg zero_le_one (norm_nonneg _)
  have hρ : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
  have hρ₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hShift (k q : Space3) : w k ≤ (1 + ‖q‖) * w (k-q) := by
    have hSplit : k - l^2 • p = (k-q-l^2 • p) + q := by abel
    have hq : ‖l⁻¹ • q‖ ≤ ‖q‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ]
      exact mul_le_of_le_one_left (norm_nonneg _) hρ₁
    change 1 + ‖l⁻¹ • (k-l^2 • p)‖ ≤ (1 + ‖q‖) * (1 + ‖l⁻¹ • (k-q-l^2 • p)‖)
    calc
      _ = 1 + ‖l⁻¹ • (k-q-l^2 • p) + l⁻¹ • q‖ := by rw [← smul_add, ← hSplit]
      _ ≤ 1 + (‖l⁻¹ • (k-q-l^2 • p)‖ + ‖q‖) :=
        add_le_add_right ((norm_add_le _ _).trans (add_le_add_right hq _)) _
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg (l⁻¹ • (k-q-l^2 • p)))]
  have hh : Measurable h := ((measurable_const.add continuous_norm.measurable).pow_const m).mul hd.norm
  have hv : Measurable v := (hW.measurable.pow_const m).smul hu
  let K₀ (z : Space3 × Space3) := d z.2 * u (z.1-z.2)
  have hK₀ : Measurable K₀ :=
    (hd.comp measurable_snd).mul (hu.comp (measurable_fst.sub measurable_snd))
  have hP : Measurable P := by
    change Measurable (fun k => (radialAngularFactor : ℂ) * ∫ q, K₀ (k,q))
    exact measurable_const.mul hK₀.stronglyMeasurable.integral_prod_right'.measurable
  let K (k q : Space3) := (w k)^m • K₀ (k,q)
  have hK : Measurable (fun z : Space3 × Space3 => K z.1 z.2) :=
    ((hW.measurable.pow_const m).comp measurable_fst).smul hK₀
  have hBound (k q : Space3) : ‖K k q‖ ≤ 1 * h q * ‖v (k-q)‖ := by
    dsimp only [K, K₀]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hW₀ k) _)]
    calc
      _ ≤ ((1 + ‖q‖) * w (k-q))^m * ‖d q * u (k-q)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hW₀ k) (hShift k q) m) (norm_nonneg _)
      _ = _ := by
        change ((1 + ‖q‖) * w (k-q))^m * ‖d q * u (k-q)‖ =
          1 * ((1 + ‖q‖)^m * ‖d q‖) * ‖(w (k-q))^m • u (k-q)‖
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hW₀ (k-q)) _), norm_mul, mul_pow]
        ring
  obtain ⟨_, hR₂, hR⟩ := flight_frame_spectral_integral hv hv₂ hh hi hK zero_le_one hBound
  have hRead : V = fun k => (radialAngularFactor : ℂ) * ∫ q, K k q := by
    funext k
    change (w k)^m • ((radialAngularFactor : ℂ) * ∫ q, K₀ (k,q)) = _
    simp only [K, Complex.real_smul, integral_const_mul]
    ring
  refine ⟨hP, ?_, ?_⟩
  · rw [hRead]
    exact hR₂
  · rw [hRead]
    simpa only [mul_one] using hR

end QG.Scalar.Fields
