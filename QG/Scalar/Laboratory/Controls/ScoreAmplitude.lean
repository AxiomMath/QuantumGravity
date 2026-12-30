import QG.Boson.Labels

/-! Spatial quadratures of physical score labels and their Fourier dilation. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Labels

private theorem amplitude_fourier {h : ℝ} (hh : 0 < h) (z : Label)
    (k : Space3) (a : Component) :
    amplitude h z k a = (Real.sqrt (2 * h) : ℂ)⁻¹ *
      ((Real.sqrt ‖k‖ : ℂ) * fourierSlice z.1 k a +
        Complex.I * ((Real.sqrt ‖k‖ : ℂ)⁻¹ * fourierSlice z.2 k a)) := by
  simp only [amplitude_eq_weighted hh, fieldScale, weightedSlice, positionWeight, momentumWeight,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_inv]

private theorem mate_amplitude_fourier {h : ℝ} (hh : 0 < h) (z : Label)
    (k : Space3) (a : Component) :
    realMate (amplitude h z) k a = (Real.sqrt (2 * h) : ℂ)⁻¹ *
      ((Real.sqrt ‖k‖ : ℂ) * fourierSlice z.1 k a -
        Complex.I * ((Real.sqrt ‖k‖ : ℂ)⁻¹ * fourierSlice z.2 k a)) := by
  have hq : conj (fourierSlice z.1 (-k) a) = fourierSlice z.1 k a :=
    congrFun (congrFun (fourierSlice_mate z.1) k) a
  have hp : conj (fourierSlice z.2 (-k) a) = fourierSlice z.2 k a :=
    congrFun (congrFun (fourierSlice_mate z.2) k) a
  rw [realMate, amplitude_fourier hh]
  simp only [map_mul, map_inv₀, map_add, norm_neg, Complex.conj_ofReal, Complex.conj_I,
    hq, hp, neg_mul, sub_eq_add_neg]

/-- Recover the two real-label Fourier slices from the amplitude
and its reflected conjugate at nonzero momentum. -/
theorem amplitude_slice_quadratures {h : ℝ} (hh : 0 < h) (z : Label)
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    fourierSlice z.1 k a = ((Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ)⁻¹ / 2) *
      (amplitude h z k a + realMate (amplitude h z) k a) ∧
    fourierSlice z.2 k a = (-Complex.I * (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ) / 2) *
      (amplitude h z k a - realMate (amplitude h z) k a) := by
  let H : ℂ := Real.sqrt (2 * h)
  let K : ℂ := Real.sqrt ‖k‖
  have hH : H ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  have hq : amplitude h z k a + realMate (amplitude h z) k a =
      2 * (H⁻¹ * (K * fourierSlice z.1 k a)) := by
    rw [amplitude_fourier hh, mate_amplitude_fourier hh]
    unfold H K
    ring
  have hp : amplitude h z k a - realMate (amplitude h z) k a =
      2 * (H⁻¹ * (Complex.I * (K⁻¹ * fourierSlice z.2 k a))) := by
    rw [amplitude_fourier hh, mate_amplitude_fourier hh]
    unfold H K
    ring
  constructor
  · rw [hq]
    change fourierSlice z.1 k a = (H * K⁻¹ / 2) * (2 * (H⁻¹ * (K * fourierSlice z.1 k a)))
    field_simp
  · rw [hp]
    change fourierSlice z.2 k a = (-Complex.I * H * K / 2) *
      (2 * (H⁻¹ * (Complex.I * (K⁻¹ * fourierSlice z.2 k a))))
    symm
    calc
      _ = -(Complex.I * Complex.I) * fourierSlice z.2 k a := by field_simp
      _ = _ := by simp [Complex.I_mul_I]

private theorem tone_cancel (A F M : ℂ) :
    (A * (F + M) - Complex.I * (A * (Complex.I * F - Complex.I * M))) / 2 = A * F ∧
    (A * (F + M) + Complex.I * (A * (Complex.I * F - Complex.I * M))) / 2 = A * M := by
  have h : Complex.I * (A * (Complex.I * F - Complex.I * M)) = A * (-F + M) := by
    rw [mul_left_comm, mul_sub, ← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [h]
  constructor <;> ring

/-- The positive Fourier tone of the two score quadratures selects the
original amplitude. The negative tone selects its reflected conjugate
with the opposite momentum phase. -/
theorem scoreFourier_quadratures {h : ℝ} (hh : 0 < h) {f : Amp} (u v : Label)
    (hu : amplitude h u = f) (hv : amplitude h v = Complex.I • f)
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    (fourierSlice u.1 k a - Complex.I * fourierSlice v.1 k a) / 2 =
      ((Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ)⁻¹ / 2) * f k a ∧
    (fourierSlice u.2 k a - Complex.I * fourierSlice v.2 k a) / 2 =
      (-Complex.I * (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ) / 2) * f k a ∧
    (fourierSlice u.1 k a + Complex.I * fourierSlice v.1 k a) / 2 =
      ((Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ)⁻¹ / 2) * realMate f k a ∧
    (fourierSlice u.2 k a + Complex.I * fourierSlice v.2 k a) / 2 =
      (Complex.I * (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ) / 2) * realMate f k a := by
  have hm : realMate (amplitude h v) k a = -Complex.I * realMate f k a := by
    rw [hv]
    simp only [realMate, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
  obtain ⟨huq, hup⟩ := amplitude_slice_quadratures hh u hk a
  obtain ⟨hvq, hvp⟩ := amplitude_slice_quadratures hh v hk a
  rw [hu] at huq hup
  rw [hm, hv] at hvq hvp
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add] at hvq hvp
  rw [huq, hup, hvq, hvp]
  have hq := tone_cancel ((Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ)⁻¹ / 2)
    (f k a) (realMate f k a)
  have hp := tone_cancel (-Complex.I * (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖k‖ : ℂ) / 2)
    (f k a) (-realMate f k a)
  refine ⟨hq.1, ?_, hq.2, ?_⟩
  · convert hp.1 using 1
    ring
  · convert hp.2 using 1 <;> ring

/-- The score tones in the original Fourier transform convention, with the
configuration and momentum multipliers at the same nonzero momentum. -/
theorem scoreTransform_quadratures (c : Constants) {f : Amp} (u v : Label)
    (hu : amplitude c.hbar u = f) (hv : amplitude c.hbar v = Complex.I • f)
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    (transform (sliceComponent a u.1) k - Complex.I * transform (sliceComponent a v.1) k) / 2 =
      ((Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / (2 * (‖k‖ : ℂ))) * f k a ∧
    (transform (sliceComponent a u.2) k - Complex.I * transform (sliceComponent a v.2) k) / 2 =
      (-Complex.I * (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / 2) * f k a ∧
    (transform (sliceComponent a u.1) k + Complex.I * transform (sliceComponent a v.1) k) / 2 =
      ((Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / (2 * (‖k‖ : ℂ))) * realMate f k a ∧
    (transform (sliceComponent a u.2) k + Complex.I * transform (sliceComponent a v.2) k) / 2 =
      (Complex.I * (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / 2) * realMate f k a := by
  let H : ℂ := Real.sqrt (2 * c.hbar)
  let K : ℂ := Real.sqrt ‖k‖
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  have hKsq : K ^ 2 = (‖k‖ : ℂ) := by
    dsimp [K]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg k)]
  have hroot : (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) = H * K := by
    rw [Real.sqrt_mul (mul_nonneg (by norm_num) c.quantum.le), Complex.ofReal_mul]
  have hq : H * K⁻¹ / 2 = (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / (2 * (‖k‖ : ℂ)) := by
    rw [hroot, ← hKsq]
    field_simp
  have hp₁ : -Complex.I * H * K / 2 = -Complex.I * (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / 2 := by
    rw [hroot, mul_assoc]
  have hp₂ : Complex.I * H * K / 2 = Complex.I * (Real.sqrt (2 * c.hbar * ‖k‖) : ℂ) / 2 := by
    rw [hroot, mul_assoc]
  dsimp [H, K] at hq hp₁ hp₂
  simpa only [fourierSlice_component, transformSchwartz_apply, hq, hp₁, hp₂] using
      scoreFourier_quadratures c.quantum u v hu hv hk a

/-- Dilation of the argument of the original Fourier integral uses
Lebesgue measure on three-dimensional space. -/
theorem scoreTransform_comp_smul {b : ℝ} (hb : 0 < b) (F : Function3) (k : Space3) :
    transform (fun p => F (b • p)) k = ((b ^ 3)⁻¹ : ℝ) * transform F (b⁻¹ • k) := by
  let G : Space3 → ℂ := fun p => Complex.exp (-Complex.I * ⟪b⁻¹ • k, p⟫_ℝ) * F p
  have hphase (p : Space3) : ⟪b⁻¹ • k, b • p⟫_ℝ = ⟪k, p⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have h : (fun p : Space3 => Complex.exp (-Complex.I * ⟪k,p⟫_ℝ) * (F (b • p) : ℂ)) =
      fun p => G (b • p) := by
    funext p
    simp only [G, hphase]
  unfold transform
  rw [h, Measure.integral_comp_smul_of_nonneg volume G b (hR := hb.le),
    finrank_euclideanSpace_fin]
  simp only [Complex.real_smul]
  change _ * (_ * (∫ p, G p)) = _ * (_ * (∫ p, G p))
  exact mul_left_comm _ _ _

/-- The momentum slice carries one additional factor of the spatial
rescaling parameter. -/
theorem scoreTransform_mul_comp_smul {b : ℝ} (hb : 0 < b) (F : Function3) (k : Space3) :
    transform (fun p => b * F (b • p)) k =
      ((b ^ 3)⁻¹ : ℝ) * (b : ℂ) * transform F (b⁻¹ • k) := by
  have h : transform (fun p => b * F (b • p)) k =
      (b : ℂ) * transform (fun p => F (b • p)) k := by
    have he : (fun p : Space3 => Complex.exp (-Complex.I * ⟪k,p⟫_ℝ) * (↑(b * F (b • p)) : ℂ)) =
        fun p => (b : ℂ) * (Complex.exp (-Complex.I * ⟪k,p⟫_ℝ) * (F (b • p) : ℂ)) := by
      funext p
      rw [Complex.ofReal_mul, mul_left_comm]
    unfold transform
    rw [he, integral_const_mul, mul_left_comm]
  rw [h, scoreTransform_comp_smul hb]
  push_cast
  ring

/-- Fourier transform of the configuration and momentum components of
the physical score rescaling. -/
theorem scoreSliceFourier_dilate {b : ℝ} (hb : 0 < b) (z : Label) (a : Component) (k : Space3) :
    transform (fun p => sliceComponent a z.1 (b • p)) k =
      ((b ^ 3)⁻¹ : ℝ) * fourierSlice z.1 (b⁻¹ • k) a ∧
    transform (fun p => b * sliceComponent a z.2 (b • p)) k =
      ((b ^ 3)⁻¹ : ℝ) * (b : ℂ) * fourierSlice z.2 (b⁻¹ • k) a := by
  constructor
  · rw [scoreTransform_comp_smul hb, fourierSlice_component, transformSchwartz_apply]
  · rw [scoreTransform_mul_comp_smul hb, fourierSlice_component, transformSchwartz_apply]

/-- Both Fourier tones after the physical score rescaling. The weights
are evaluated at the pulled-back momentum and the Jacobian is common
to both canonical slices. -/
theorem scoreFourier_dilated_quadratures {h b : ℝ} (hh : 0 < h) (hb : 0 < b) {f : Amp}
    (u v : Label) (hu : amplitude h u = f) (hv : amplitude h v = Complex.I • f)
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    let ξ : Space3 := b⁻¹ • k
    let Q (z : Label) := transform (fun p => sliceComponent a z.1 (b • p)) k
    let P (z : Label) := transform (fun p => b * sliceComponent a z.2 (b • p)) k
    let J : ℂ := ((b ^ 3)⁻¹ : ℝ)
    let q : ℂ := (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖ξ‖ : ℂ)⁻¹ / 2
    let p : ℂ := (Real.sqrt (2 * h) : ℂ) * (Real.sqrt ‖ξ‖ : ℂ) / 2
    (Q u - Complex.I * Q v) / 2 = J * (q * f ξ a) ∧
    (P u - Complex.I * P v) / 2 = J * b * ((-Complex.I * p) * f ξ a) ∧
    (Q u + Complex.I * Q v) / 2 = J * (q * realMate f ξ a) ∧
    (P u + Complex.I * P v) / 2 = J * b * ((Complex.I * p) * realMate f ξ a) := by
  have hξ : b⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero hb.ne') hk
  obtain ⟨hqp, hpp, hqm, hpm⟩ := scoreFourier_quadratures hh u v hu hv hξ a
  obtain ⟨hqu, hpu⟩ := scoreSliceFourier_dilate hb u a k
  obtain ⟨hqv, hpv⟩ := scoreSliceFourier_dilate hb v a k
  dsimp only
  rw [hqu, hpu, hqv, hpv]
  have hsub (J A B : ℂ) : (J * A - Complex.I * (J * B)) / 2 =
      J * ((A - Complex.I * B) / 2) := by ring
  have hadd (J A B : ℂ) : (J * A + Complex.I * (J * B)) / 2 =
      J * ((A + Complex.I * B) / 2) := by ring
  rw [hsub, hsub, hadd, hadd, hqp, hpp, hqm, hpm]
  constructor
  · rfl
  · constructor
    · ring
    · constructor
      · rfl
      · ring

end QG.Scalar.Laboratory
