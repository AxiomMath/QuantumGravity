import QG.Scalar.Fields.SplitStress.LabSplitBumps
import QG.Scalar.Fields.SplitStress.LabSplitAxes
import QG.Scalar.Fields.SplitStress.LabSplitFramePrice
import QG.Geometry.Constraints.Hessian
import QG.Boson.Labels.Fourier

/-! The spatial Fourier factor and the ordinary derivative legs of the resolved stress
calculation (`sp:III:stress`). -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (centerBump)
open QG.Geometry (complexTest fourier_testD testD)
open Boson.Labels (transformSchwartz transformSchwartz_apply)

set_option autoImplicit false

/-- The normalization of the transform on three-dimensional space. -/
def labSplitFourierNormalization : ℝ := (2 * Real.pi) ^ (-3 / 2 : ℝ)

/-- The phase of a spatial translation in the convention. -/
def labSplitTranslationPhase (k r : Space3) : ℂ :=
  Complex.exp (-Complex.I * (⟪k,r⟫_ℝ : ℂ))

theorem labSplitTranslationPhase_norm (k r : Space3) : ‖labSplitTranslationPhase k r‖ = 1 := by
  simp [labSplitTranslationPhase, Complex.norm_exp, Complex.mul_re]

/-- The transform of the centred, normalized spatial profile factors into
its translation phase and the transform of the fixed profile at scaled momentum. -/
theorem labSplitSpace_transform (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r k : Space3) :
    transform (labSplitSpace R ρ hρ r) k =
      labSplitTranslationPhase k r * transform R.u (ρ • k) := by
  let H (x : Space3) := Complex.exp (-Complex.I * (⟪k,x⟫_ℝ : ℂ)) *
    (labSplitSpace R ρ hρ r x : ℂ)
  let J (x : Space3) := Complex.exp (-Complex.I * (⟪ρ • k,x⟫_ℝ : ℂ)) * (R.u x : ℂ)
  let d : ℂ := (ρ : ℂ) ^ 3
  have hterm (x : Space3) : H (x + r) = (labSplitTranslationPhase k r / d) * J (ρ⁻¹ • x) := by
    have hinner : ⟪ρ • k,ρ⁻¹ • x⟫_ℝ = ⟪k,x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    dsimp only [H, J, labSplitTranslationPhase, d]
    rw [labSplit_centerFormula, centerBump, add_sub_cancel_right, hinner, inner_add_right]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  have hIntegral : (∫ x, H x) = labSplitTranslationPhase k r * ∫ x, J x := by
    rw [← integral_add_right_eq_self H r]
    simp_rw [hterm]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume J hρ.le,
      finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_pow]
    change labSplitTranslationPhase k r / d * (d * ∫ x, J x) = _
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne'))]
  change (labSplitFourierNormalization : ℂ) * (∫ x, H x) =
    labSplitTranslationPhase k r * ((labSplitFourierNormalization : ℂ) * ∫ x, J x)
  rw [hIntegral, mul_left_comm]

/-- At the stage width the translation phase is independent of the stage. -/
theorem labSplitBump_transform (R : Smoothing) (n : ℕ) (r k : Space3) :
    transform (labSplitBump R n r) k =
      labSplitTranslationPhase k r * transform R.u (((n + 1 : ℝ)⁻¹) • k) :=
  labSplitSpace_transform R (by positivity) r k

theorem labSplitFourierProfile_zero (R : Smoothing) :
    transform R.u 0 = (labSplitFourierNormalization : ℂ) := by
  change (labSplitFourierNormalization : ℂ) *
    (∫ x, Complex.exp (-Complex.I * (⟪(0 : Space3),x⟫_ℝ : ℂ)) * (R.u x : ℂ)) = _
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal (f := R.u), R.space.2.2.2.2, Complex.ofReal_one, mul_one]

/-- Positivity and the unit integral of the fixed spatial profile bound its transform at
every momentum by the normalization. -/
theorem labSplitFourierProfile_norm_le (R : Smoothing) (k : Space3) :
    ‖transform R.u k‖ ≤ labSplitFourierNormalization := by
  have h₀ : 0 ≤ labSplitFourierNormalization := by unfold labSplitFourierNormalization; positivity
  change ‖(labSplitFourierNormalization : ℂ) *
    (∫ x, labSplitTranslationPhase k x * (R.u x : ℂ))‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
  have hi : ‖∫ x, labSplitTranslationPhase k x * (R.u x : ℂ)‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, labSplitTranslationPhase_norm, one_mul, Complex.norm_real]
    simp_rw [Real.norm_of_nonneg (R.space.2.2.2.1 _)]
    exact R.space.2.2.2.2
  exact mul_le_of_le_one_right h₀ hi

/-- The normalized spatial transform has the same bound at each width and centre. -/
theorem labSplitSpace_transform_norm_le (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r k : Space3) :
    ‖transform (labSplitSpace R ρ hρ r) k‖ ≤ labSplitFourierNormalization := by
  rw [labSplitSpace_transform R hρ, norm_mul, labSplitTranslationPhase_norm, one_mul]
  exact labSplitFourierProfile_norm_le R (ρ • k)

theorem labSplitBump_transform_norm_le (R : Smoothing) (n : ℕ) (r k : Space3) :
    ‖transform (labSplitBump R n r) k‖ ≤ labSplitFourierNormalization :=
  labSplitSpace_transform_norm_le R (by positivity) r k

/-- For each fixed momentum the profile factor tends to its zero-frequency value. -/
theorem labSplitFourierProfile_tendsto (R : Smoothing) (k : Space3) :
    Tendsto (fun n : ℕ => transform R.u (((n + 1 : ℝ)⁻¹) • k)) atTop
      (𝓝 (labSplitFourierNormalization : ℂ)) := by
  have hwidth : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hk : Tendsto (fun _ : ℕ => k) atTop (𝓝 k) := tendsto_const_nhds
  have hscale : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) • k) atTop (𝓝 0) := by
    simpa only [zero_smul] using hwidth.smul hk
  have h := ((transformSchwartz R.u).continuous.continuousAt (x := (0 : Space3))).tendsto.comp hscale
  change Tendsto (fun n : ℕ => transformSchwartz R.u (((n + 1 : ℝ)⁻¹) • k)) atTop
    (𝓝 (transformSchwartz R.u 0)) at h
  simpa only [transformSchwartz_apply, labSplitFourierProfile_zero] using h

/-- The bump transform tends to the normalizing constant times the fixed phase. -/
theorem labSplitBump_transform_tendsto (R : Smoothing) (r k : Space3) :
    Tendsto (fun n => transform (labSplitBump R n r) k) atTop
      (𝓝 (labSplitTranslationPhase k r * (labSplitFourierNormalization : ℂ))) := by
  simp_rw [labSplitBump_transform]
  exact (labSplitFourierProfile_tendsto R k).const_mul (labSplitTranslationPhase k r)

private theorem labSplit_transform_convention (u : Test) (k : Space3) :
    transform u k = (labSplitFourierNormalization : ℂ) *
      (𝓕 (complexTest u)) ((2 * Real.pi)⁻¹ • k) := by
  rw [← transformSchwartz_apply]
  rfl

private theorem labSplit_transform_testD (a : Axis) (u : Test) (k : Space3) :
    transformSchwartz (testD a u) k = Complex.I * (k a : ℂ) * transformSchwartz u k := by
  rw [transformSchwartz_apply, transformSchwartz_apply, labSplit_transform_convention,
    fourier_testD, labSplit_transform_convention]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hn : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  field_simp [hn]
  push_cast
  ring

private def labSplitYNumerator (c : Constants) (h : Mat3) (j : Index) (k : Space3) : ℝ :=
  Fin.cases ((-c.hbar / Real.sqrt h.det) * ‖k‖)
    (fun a => c.hbar * ∑ b : Axis, labSplitFrame h a b * k b) j

/-- The ordinary one-particle leg coefficient, independent of the scalar test. -/
def labSplitY (c : Constants) (h : Mat3) (j : Index) (k : Space3) (i : Component) : ℂ :=
  Sum.elim (fun _ => 0)
    (fun _ => (labSplitYNumerator c h j k / Real.sqrt (2 * c.hbar * ‖k‖) : ℝ)) i

private theorem labSplit_spatial_transform (c : Constants) (h : Mat3) (j : Axis)
    (u : Test) (k : Space3) :
    transform ((-c.hbar) • ∑ a : Axis, labSplitFrame h j a • testD a u : Test) k =
      ((-c.hbar * ∑ a : Axis, labSplitFrame h j a * k a : ℝ) : ℂ) *
        Complex.I * transform u k := by
  rw [← transformSchwartz_apply, ← transformSchwartz_apply u k]
  simp only [map_smul, map_sum, smul_apply, sum_apply, Complex.real_smul,
    labSplit_transform_testD, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The one-particle amplitude factors for all labels, momenta and components. -/
theorem labSplitAxes_amplitude (c : Constants) (h : Mat3) (u : Test) (j : Index)
    (k : Space3) (i : Component) :
    amplitude c.hbar (labSplitAxes c h u j) k i = labSplitY c h j k i * transform u k := by
  have hzero : transform (0 : Function3) k = 0 := by
    change transform (0 : Test) k = 0
    rw [← transformSchwartz_apply, map_zero, zero_apply]
  have hzero_sc : transform ((0 : Slice).2) k = 0 := hzero
  cases i with
  | inl ij =>
    cases j using Fin.cases <;> simp [amplitude, labSplitAxes, labSplitY, fourierSlice, hzero]
  | inr z =>
    cases j using Fin.cases with
    | zero =>
      simp only [amplitude, labSplitAxes, fourierSlice, Sum.elim_inr, labSplitY, labSplitYNumerator,
        Fin.cases_zero, hzero_sc, mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_mul]
      rw [← transformSchwartz_apply, map_smul, smul_apply, Complex.real_smul,
        transformSchwartz_apply, Complex.ofReal_div, Complex.ofReal_neg]
      ring
    | succ a =>
      simp only [amplitude, labSplitAxes, fourierSlice, Sum.elim_inr, labSplitY, labSplitYNumerator,
        Fin.cases_succ, hzero_sc, mul_zero, zero_add, Complex.ofReal_div, Complex.ofReal_mul]
      rw [labSplit_spatial_transform, Complex.ofReal_mul, Complex.ofReal_neg,
        show Complex.I * ((-(c.hbar : ℂ) * (↑(∑ b : Axis, labSplitFrame h a b * k b) : ℂ)) *
          Complex.I * transform u k) =
          (c.hbar : ℂ) * (↑(∑ b : Axis, labSplitFrame h a b * k b) : ℂ) * transform u k by
            calc
              _ = -(Complex.I * Complex.I) *
                  ((c.hbar : ℂ) * (↑(∑ b : Axis, labSplitFrame h a b * k b) : ℂ) * transform u k) := by ring
              _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]]
      ring

/-- The stage-bump amplitude separates the ordinary leg, the centre, and the
fixed profile evaluated at the stage momentum. -/
theorem labSplitBumpAxes_amplitude (c : Constants) (h : Mat3) (R : Smoothing) (n : ℕ)
    (r : Space3) (j : Index) (k : Space3) (i : Component) :
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n r) j) k i =
      (labSplitY c h j k i * labSplitTranslationPhase k r) *
        transform R.u (((n + 1 : ℝ)⁻¹) • k) := by
  rw [labSplitAxes_amplitude, labSplitBump_transform, mul_assoc]

private theorem labSplitYNumerator_abs_le (c : Constants) (h : Mat3) {B : ℝ}
    (hB : 0 ≤ B) (hdet : (Real.sqrt h.det)⁻¹ ≤ B)
    (hframe : ∀ a b, |labSplitFrame h a b| ≤ B) (j : Index) (k : Space3) :
    |labSplitYNumerator c h j k| ≤ 3 * c.hbar * B * ‖k‖ := by
  cases j using Fin.cases with
  | zero =>
    rw [labSplitYNumerator, Fin.cases_zero, abs_mul, abs_div, abs_neg, abs_of_pos c.quantum,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _), div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hdet c.quantum.le).trans
      (by nlinarith [mul_nonneg c.quantum.le hB])
  | succ a =>
    have hsum : |∑ b : Axis, labSplitFrame h a b * k b| ≤ 3 * B * ‖k‖ := by
      calc
        _ ≤ ∑ b : Axis, |labSplitFrame h a b * k b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Axis, B * ‖k‖ := by
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul]
          exact mul_le_mul (hframe a b) (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k b)
            (abs_nonneg _) hB
        _ = _ := by simp [Axis, Finset.sum_const, mul_assoc]
    rw [labSplitYNumerator, Fin.cases_succ, abs_mul, abs_of_pos c.quantum]
    exact (mul_le_mul_of_nonneg_left hsum c.quantum.le).trans_eq (by ring)

/-- Every ordinary leg coefficient vanishes at zero momentum. -/
theorem labSplitY_zero (c : Constants) (h : Mat3) (j : Index) (i : Component) :
    labSplitY c h j 0 i = 0 := by
  cases i <;> simp [labSplitY]

/-- On the positive definite laboratory metrics within the entrywise tolerance,
one constant depending on the fixed constants bounds all leg coefficients. -/
theorem labSplitY_norm_le (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ h : Mat3, h.PosDef →
      (∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) →
      ∀ j k i, ‖labSplitY c h j k i‖ ≤ C * Real.sqrt ‖k‖ := by
  obtain ⟨B, hB, hprice⟩ := labSplit_frame_price
  let D := Real.sqrt (2 * c.hbar)
  have hD : 0 < D := Real.sqrt_pos.2 (mul_pos two_pos c.quantum)
  let P := 3 * c.hbar * B
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (by norm_num) c.quantum.le) hB
  refine ⟨P / D, div_nonneg hP hD.le, fun h hh hclose j k i => ?_⟩
  by_cases hk : k = 0
  · simp [hk, labSplitY_zero]
  have hroot : 0 < Real.sqrt ‖k‖ := Real.sqrt_pos.2 (norm_pos_iff.mpr hk)
  obtain ⟨hdet, hframe⟩ := hprice h hh hclose
  cases i with
  | inl a =>
    simp only [labSplitY, Sum.elim_inl, norm_zero]
    positivity
  | inr a =>
    simp only [labSplitY, Sum.elim_inr, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_mul (mul_nonneg two_pos.le c.quantum.le)]
    apply (div_le_iff₀ (mul_pos hD hroot)).2
    calc
      _ ≤ P * ‖k‖ := labSplitYNumerator_abs_le c h hB hdet hframe j k
      _ = P * (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) := by rw [Real.mul_self_sqrt (norm_nonneg k)]
      _ = _ := by
        change _ = P / D * Real.sqrt ‖k‖ * (D * Real.sqrt ‖k‖)
        field_simp

/-- The ordinary coefficients are Borel measurable, including at zero momentum. -/
theorem labSplitY_measurable (c : Constants) (h : Mat3) (j : Index) (i : Component) :
    Measurable (fun k => labSplitY c h j k i) := by
  cases i with
  | inl a => exact measurable_const
  | inr a =>
    cases j using Fin.cases with
    | zero =>
      change Measurable (fun k : Space3 =>
        ((-c.hbar / Real.sqrt h.det * ‖k‖ / Real.sqrt (2 * c.hbar * ‖k‖) : ℝ) : ℂ))
      fun_prop
    | succ j =>
      change Measurable (fun k : Space3 =>
        ((c.hbar * (∑ b : Axis, labSplitFrame h j b * k b) /
          Real.sqrt (2 * c.hbar * ‖k‖) : ℝ) : ℂ))
      fun_prop

end QG.Scalar.Fields
