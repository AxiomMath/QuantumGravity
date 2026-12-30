import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! Physical ordered Sobolev jets at an arbitrary Fourier energy order. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Canonical.BH.RegularFlow

open private spatialWeight_norm_le spatialWeight_measurable bracket_pos energyWeight_norm
  spectralMultiplier spectralMultiplier_ae spectralMultiplier_norm weightedSpectrum_ae
  weightedSpectrum_measurable realInverseAngular realInverseAngular_norm realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem radial_norm_pow_le_bracket (k : Space3) {n m : ℕ} (hn : n ≤ m) :
    ‖k‖ ^ n ≤ bracket k ^ m := by
  have hbr : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (by linarith)
  have hbr₁ : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hbr n).trans (pow_le_pow_right₀ hbr₁ hn)

private theorem radial_position_weight_bound {m : ℕ} {a : List Axis}
    (h₁ : 1 ≤ a.length) (h₂ : a.length ≤ m + 1) (k : Space3) :
    ‖energyFourierWeight m (spatialWeight a positionFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hb : 0 ≤ bracket k ^ m := pow_nonneg (bracket_pos k).le _
  have hi : 0 ≤ (bracket k ^ m)⁻¹ := inv_nonneg.mpr hb
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a positionFourierWeight k) hi).trans ?_
  have he : a.length = a.length - 1 + 1 := by omega
  rw [he, pow_succ, positionFourierWeight, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * ‖k‖), mul_inv_rev]
  have hk : ‖k‖ * ‖k‖⁻¹ ≤ 1 := by
    by_cases hz : ‖k‖ = 0 <;> simp [hz]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  have hp := radial_norm_pow_le_bracket k (n := a.length - 1) (m := m) (by omega)
  calc
    _ = (bracket k ^ m)⁻¹ * (‖k‖ ^ (a.length - 1) * (‖k‖ * ‖k‖⁻¹) * (Real.sqrt 2)⁻¹) := by ring
    _ ≤ (bracket k ^ m)⁻¹ * (bracket k ^ m * 1 * 1) := by gcongr
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private theorem radial_velocity_weight_bound {m : ℕ} {a : List Axis}
    (h : a.length ≤ m) (k : Space3) :
    ‖energyFourierWeight m (spatialWeight a velocityFourierWeight) k‖ ≤ 1 := by
  rw [energyWeight_norm]
  have hb : 0 ≤ bracket k ^ m := pow_nonneg (bracket_pos k).le _
  have hi : 0 ≤ (bracket k ^ m)⁻¹ := inv_nonneg.mpr hb
  refine (mul_le_mul_of_nonneg_left (spatialWeight_norm_le a velocityFourierWeight k) hi).trans ?_
  simp only [velocityFourierWeight, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  have hs : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by norm_num [Real.le_sqrt] : 1 ≤ Real.sqrt 2)
  calc
    _ ≤ (bracket k ^ m)⁻¹ * (bracket k ^ m * 1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (radial_norm_pow_le_bracket k h) hs (inv_nonneg.mpr (Real.sqrt_nonneg _)) hb) hi
    _ = 1 := by simp [pow_ne_zero _ (bracket_pos k).ne']

private theorem radial_physical_spectrum_price {m l : ℕ} {y : Amp} (hy : X m y) (hl : X l y)
    {W : Space3 → ℂ} (hW : Measurable W) (hM : MemLp (energyFourierWeight l W) 2 volume)
    (hB : ∀ k, ‖energyFourierWeight m W k‖ ≤ 1) (sign : ℝ) (i : Component) :
    let f := inverseReal (fun k => W k * (y k i + sign • realMate y k i))
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ (1 + ‖sign‖) * xNorm m y := by
  let Wm := weightedSpectrum_measurable m hW
  let u := fourierSlot sign i (coordinates m y)
  let F := spectralMultiplier Wm hB u
  let s := fun k => W k * (y k i + sign • realMate y k i)
  have he : ⇑F =ᵐ[volume] s :=
    (spectralMultiplier_ae Wm hB u).trans (weightedSpectrum_ae hy sign i)
  have hs : MemLp s 2 volume := (memLp_congr_ae he).mp (Lp.memLp F)
  have hF : F = hs.toLp s := Lp.ext (he.trans hs.coeFn_toLp.symm)
  have hr : ⇑(realInverseAngular F) =ᵐ[volume] inverseReal s := by
    rw [hF]
    exact realInverseAngular_toLp_ae (spectrum_integrable hl hM sign i) hs
  refine ⟨(memLp_congr_ae hr).mp (Lp.memLp _), ?_⟩
  change lpNorm (inverseReal s) 2 volume ≤ _
  rw [lpNorm, ← eLpNorm_congr_ae hr, ← Lp.norm_def]
  exact (realInverseAngular_norm F).trans ((spectralMultiplier_norm Wm hB u).trans
    (((fourierSlot sign i).le_opNorm _).trans (mul_le_mul (fourierSlot_norm _ _)
      (coordinates_norm_le_xNorm hy) (norm_nonneg _) (by positivity))))

/-- The energy norm controls physical configuration derivatives of positive order
through one more than the energy order. -/
theorem radial_position_word_l2 {m : ℕ} (a : List Axis) (h₁ : 1 ≤ a.length) (h₂ : a.length ≤ m + 1)
    {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (spatialDerivative (position y i) a) 2 volume ∧
      lpNorm (spatialDerivative (position y i) a) 2 volume ≤ 2 * xNorm m y := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  simpa only [norm_one, one_add_one_eq_two] using radial_physical_spectrum_price (hy m)
    (hy (a.length + 2)) (spatialWeight_measurable a (by unfold positionFourierWeight; fun_prop))
    hw (radial_position_weight_bound h₁ h₂) 1 i

/-- The energy norm controls physical momentum derivatives through the energy order. -/
theorem radial_velocity_word_l2 {m : ℕ} (a : List Axis) (h : a.length ≤ m)
    {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (spatialDerivative (velocity y i) a) 2 volume ∧
      lpNorm (spatialDerivative (velocity y i) a) 2 volume ≤ 2 * xNorm m y := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := a.length + 2) le_rfl hy i
  rw [he]
  simpa only [norm_neg, norm_one, one_add_one_eq_two] using radial_physical_spectrum_price (hy m)
    (hy (a.length + 2)) (W := spatialWeight a velocityFourierWeight)
    (spatialWeight_measurable a measurable_const) hw (radial_velocity_weight_bound h) (-1) i

end QG.Scalar.Geometry
