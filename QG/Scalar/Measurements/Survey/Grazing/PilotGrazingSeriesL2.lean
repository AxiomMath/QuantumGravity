import QG.ScalarModel.Observables
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Physical volume estimates for pointwise grazing series residuals. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel MeasureTheory
open scoped ENNReal

set_option autoImplicit false

theorem pilotGrazingSeries_L2 :
    ∃ C ≥ (1:ℝ), ∀ {l B : ℝ}, 0 < l → 0 ≤ B → ∀ (y : Space3) (f : Space3 → ℂ),
      AEStronglyMeasurable f volume →
      (∀ z, (1+‖l • (z-y)‖)^3 * ‖f z‖ ≤ (l * Real.sqrt l) * B) →
      ∃ h : MemLp f 2 volume, ‖h.toLp f‖ ≤ C*B := by
  let w (X : Space3) := ((1 + ‖X‖)^6)⁻¹
  have hDim : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  have hw : Integrable w volume := by
    have hWeight (X : Space3) : (1 + ‖X‖) ^ (-(6 : ℝ)) = w X := by
      rw [Real.rpow_neg (by positivity)]
      exact congrArg Inv.inv (Real.rpow_natCast _ 6)
    simpa only [hWeight] using
      (integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 6) (by rw [hDim]; norm_num))
  let I := ∫ X, w X
  have hI : 0 ≤ I := integral_nonneg fun X => inv_nonneg.mpr (by positivity)
  let C := max 1 (Real.sqrt I)
  have hC : 1 ≤ C := le_max_left _ _
  have hIC : I ≤ C^2 := by
    calc
      I = (Real.sqrt I)^2 := (Real.sq_sqrt hI).symm
      _ ≤ C^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  refine ⟨C, hC, ?_⟩
  intro l B hl hB y f hf hweighted
  have hPointwise (z : Space3) : ‖f z‖^2 ≤ l^3 * B^2 * w (l • (z-y)) := by
    have hWeight : 0 < (1 + ‖l • (z-y)‖)^3 := by positivity
    have hbound : ‖f z‖ ≤ ((l * Real.sqrt l) * B) / (1 + ‖l • (z-y)‖)^3 :=
      (le_div_iff₀ hWeight).mpr (by simpa only [mul_comm] using hweighted z)
    calc
      _ ≤ (((l * Real.sqrt l) * B) / (1 + ‖l • (z-y)‖)^3)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound _
      _ = _ := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hl.le, ← pow_mul]
        simp only [w, div_eq_mul_inv]
        ring
  have hMajorant : Integrable (fun z => l^3 * B^2 * w (l • (z-y))) volume :=
    ((hw.comp_smul hl.ne').comp_sub_right y).const_mul _
  have hSquare : Integrable (fun z => ‖f z‖^2) volume := by
    refine hMajorant.mono' (hf.norm.pow 2) (ae_of_all _ fun z => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPointwise z
  have h : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf).mpr hSquare
  have hNorm : ‖h.toLp f‖^2 = ∫ z, ‖f z‖^2 := by
    let u := h.toLp f
    change ‖u‖^2 = _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with z hz
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm.trans
      (congrArg (fun c : ℂ => ‖c‖^2) hz)
  have hScale : (∫ z, l^3 * B^2 * w (l • (z-y))) = B^2 * I := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => w (l • z)) y,
      Measure.integral_comp_smul_of_nonneg volume w l (hR := hl.le), hDim, smul_eq_mul]
    change l^3 * B^2 * ((l^3)⁻¹ * I) = _
    rw [mul_comm (l^3) (B^2), mul_assoc, ← mul_assoc (l^3),
      mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
  refine ⟨h, le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans hC) hB)⟩
  rw [hNorm, mul_pow]
  calc
    _ ≤ ∫ z, l^3 * B^2 * w (l • (z-y)) := integral_mono hSquare hMajorant hPointwise
    _ = B^2 * I := hScale
    _ ≤ C^2 * B^2 := (mul_le_mul_of_nonneg_left hIC (sq_nonneg B)).trans_eq (mul_comm _ _)

end QG.Scalar.Measurements.Stations
