import QG.Canonical.FirstOrder
import QG.Boson.Labels.Fourier

/-! The energy representatives recover all four real fields of a Schwartz label. -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Canonical.Energy
open QG.ScalarModel QG.Geometry
open QG.Boson.Labels (sliceComponent transformSchwartz transformSchwartz_apply fourierSlice_component)

private theorem scaled_transform (f : Test) (k : Space3) :
    transform f k = ((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) *
      (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM f)) ((2 * Real.pi)⁻¹ • k) := by
  calc
    _ = transformSchwartz f k := (transformSchwartz_apply f k).symm
    _ = _ := rfl

private theorem inverseReal_transform (f : Test) (x : Space3) : inverseReal (transform f) x = f x := by
  let a := 2 * Real.pi
  let d := a ^ (-3 / 2 : ℝ)
  let g := SchwartzMap.postcompCLM Complex.ofRealCLM f
  let G : Space3 → ℂ := fun p => cis (a * ⟪p, x⟫_ℝ) * (𝓕 g) p
  have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
  have hJac : d ^ 2 * a ^ 3 = 1 := by
    unfold d
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast _ 3,
      ← Real.rpow_add ha]
    norm_num
  have hterm (k : Space3) : cis ⟪k, x⟫_ℝ * transform f k = (d : ℂ) * G (a⁻¹ • k) := by
    rw [scaled_transform]
    change cis ⟪k, x⟫_ℝ * ((d : ℂ) * (𝓕 g) (a⁻¹ • k)) =
      (d : ℂ) * (cis (a * ⟪a⁻¹ • k, x⟫_ℝ) * (𝓕 g) (a⁻¹ • k))
    rw [real_inner_smul_left, ← mul_assoc a, mul_inv_cancel₀ ha.ne', one_mul, mul_left_comm]
  have hInv : (∫ k, G k) = g x := by
    calc
      _ = (𝓕⁻ (𝓕 g)) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        apply integral_congr_ae
        exact Eventually.of_forall fun k => by
          simp only [G, a, cis, smul_eq_mul, mul_comm Complex.I]
      _ = _ := by rw [FourierTransform.fourierInv_fourier_eq]
  change d * (∫ k, cis ⟪k, x⟫_ℝ * transform f k).re = f x
  simp_rw [hterm]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume G ha.le,
    finrank_euclideanSpace_fin, hInv]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, g, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  calc
    _ = (d ^ 2 * a ^ 3) * f x := by ring
    _ = _ := by rw [hJac, one_mul]

private theorem inverseReal_congr_ae {f g : Space3 → ℂ} (h : f =ᵐ[volume] g) (x : Space3) :
    inverseReal f x = inverseReal g x := by
  unfold inverseReal
  rw [integral_congr_ae (h.mono fun k hk => congrArg (fun z => cis ⟪k, x⟫_ℝ * z) hk)]

private theorem sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem energyData_apply_ne (c : Constants) (z : Label) {k : Space3} (hk : k ≠ 0)
    (i : Component) : energyData c z k i =
      (‖k‖ * fourierSlice z.1 k i + Complex.I * fourierSlice z.2 k i) / Real.sqrt 2 := by
  have hroot : (Real.sqrt (c.hbar * ‖k‖) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
  change (Real.sqrt (c.hbar * ‖k‖) : ℝ) •
      ((‖k‖ * fourierSlice z.1 k i + Complex.I * fourierSlice z.2 k i) /
        (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ)) = _
  rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.real_smul,
    Complex.ofReal_mul, mul_comm (Real.sqrt 2 : ℂ), ← div_div, ← mul_div_assoc,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hroot]

private theorem realMate_energyData_ne (c : Constants) (z : Label) {k : Space3} (hk : k ≠ 0)
    (i : Component) : realMate (energyData c z) k i =
      (‖k‖ * fourierSlice z.1 k i - Complex.I * fourierSlice z.2 k i) / Real.sqrt 2 := by
  have hq : conj (fourierSlice z.1 (-k) i) = fourierSlice z.1 k i :=
    congrFun (congrFun (QG.Boson.fourierSlice_mate z.1) k) i
  have hp : conj (fourierSlice z.2 (-k) i) = fourierSlice z.2 k i :=
    congrFun (congrFun (QG.Boson.fourierSlice_mate z.2) k) i
  rw [realMate, energyData_apply_ne c z (neg_ne_zero.mpr hk) i]
  simp only [map_div₀, map_add, map_mul, norm_neg, Complex.conj_ofReal, Complex.conj_I,
    hq, hp, neg_mul, sub_eq_add_neg]

private theorem ae_momentum_ne_zero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 :=
  ae_iff.mpr (by simp)

private theorem position_energyData (c : Constants) (z : Label) (i : Component) :
    position (energyData c z) i = (sliceComponent i z.1 : Function3) := by
  funext x
  calc
    _ = inverseReal (transform (sliceComponent i z.1)) x := by
      unfold position
      apply inverseReal_congr_ae _ x
      filter_upwards [ae_momentum_ne_zero] with k hk
      have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
      rw [energyData_apply_ne c z hk i, realMate_energyData_ne c z hk i,
        ← transformSchwartz_apply, ← fourierSlice_component, ← add_div, div_div,
        Complex.ofReal_mul, ← mul_assoc, ← pow_two, sqrt_two_sq]
      field_simp [hK]
      ring
    _ = _ := inverseReal_transform _ x

private theorem velocity_energyData (c : Constants) (z : Label) (i : Component) :
    velocity (energyData c z) i = (sliceComponent i z.2 : Function3) := by
  funext x
  calc
    _ = inverseReal (transform (sliceComponent i z.2)) x := by
      unfold velocity
      apply inverseReal_congr_ae _ x
      filter_upwards [ae_momentum_ne_zero] with k hk
      rw [energyData_apply_ne c z hk i, realMate_energyData_ne c z hk i,
        ← transformSchwartz_apply, ← fourierSlice_component, ← sub_div, ← mul_div_assoc,
        div_div, ← pow_two, sqrt_two_sq]
      apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
      linear_combination (-2 * fourierSlice z.2 k i) * Complex.I_sq
    _ = _ := inverseReal_transform _ x

theorem data_energyData (c : Constants) (z : Label) : data (energyData c z) = QG.Geometry.fields z := by
  simp only [data, QG.Geometry.fields, position_energyData, velocity_energyData]
  rfl

end QG.Canonical.Energy
