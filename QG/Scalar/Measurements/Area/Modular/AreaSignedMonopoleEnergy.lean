import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole

/-! The exact bulk energy of the signed scalar monopole. -/

noncomputable section

open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null QG.Geometry
open scoped Topology ContDiff ComplexConjugate FourierTransform InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open private LineData LineData.mk LineData.complexDerivMem LineData.fourierDeriv
  LineL2 complexProfile line_fourier_ae_transform1 line_fourier_integral_norm_sq
  transform1_neg_conj from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private signedMonopole_sqFrequency_integrable signedMonopole_scalar_norm_sq
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole
open private polar_complex gram_monopole_pair_integral from QG.Scalar.Measurements.Area.Modular.AreaFlux

private theorem signedMonopole_frequency_deriv_energy {g : ℝ → ℝ} (hg : LineData g) :
    (∫ ξ in Ioi (0 : ℝ), ξ^2 * ‖transform1 g ξ‖^2) = (∫ r, (deriv g r)^2) / 2 := by
  let q : ℝ := 2 * Real.pi
  let D := complexProfile (deriv g)
  let u := (LineData.complexDerivMem hg).toLp D
  let W (ξ : ℝ) := ξ ^ 2 * ‖transform1 g ξ‖ ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hW : Integrable W := signedMonopole_sqFrequency_integrable hg
  have hEq : (fun k => W (q*k)) =ᵐ[volume] fun k => q⁻¹ * ‖(𝓕 u : LineL2) k‖ ^ 2 := by
    filter_upwards [LineData.fourierDeriv hg, line_fourier_ae_transform1 hg] with k h₁ h₂
    change (𝓕 u : LineL2) k = _ at h₁
    simp only [h₁, h₂, ← show q = 2 * Real.pi from rfl, W, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq.le]
    field_simp [hq.ne']
    simp [Real.norm_eq_abs, sq_abs, mul_comm]
  have hWhole : (∫ ξ, W ξ) = ∫ r, (deriv g r)^2 := by
    have he : (∫ k, W (q*k)) = q⁻¹ * ∫ r, ‖u r‖^2 := by
      rw [integral_congr_ae hEq, integral_const_mul, line_fourier_integral_norm_sq]
    rw [Measure.integral_comp_mul_left W q, abs_of_pos (inv_pos.mpr hq), smul_eq_mul] at he
    have hu : (∫ r, ‖u r‖^2) = ∫ r, (deriv g r)^2 := by
      apply integral_congr_ae
      filter_upwards [(LineData.complexDerivMem hg).coeFn_toLp (f := D)] with r hr
      have hh : u r = ((deriv g r : ℝ) : ℂ) := hr
      rw [hh, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (mul_left_cancel₀ (inv_ne_zero hq.ne') he).trans hu
  have hEven (ξ : ℝ) (hξ : 0 < ξ) : W (-ξ) = W ξ := by
    simp only [W, neg_sq, transform1_neg_conj hg ξ hξ.ne', Complex.norm_conj]
  have hNeg : (∫ ξ in Iio (0 : ℝ), W ξ) = ∫ ξ in Ioi (0 : ℝ), W ξ := by
    rw [← integral_Iic_eq_integral_Iio, ← show -(0 : ℝ) = 0 by simp, ← integral_comp_neg_Ioi,
      neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi hEven
  have hu : Ioi (0 : ℝ) ∪ Iio 0 = ({0} : Set ℝ)ᶜ := by
    ext ξ
    simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  have hd : Disjoint (Ioi (0 : ℝ)) (Iio 0) := disjoint_left.mpr fun _ hp hn =>
    lt_asymm (mem_Ioi.mp hp) (mem_Iio.mp hn)
  have hFold : (∫ ξ, W ξ) = 2 * ∫ ξ in Ioi (0 : ℝ), W ξ := by
    rw [← show (∫ ξ in Ioi (0 : ℝ) ∪ Iio 0, W ξ) = ∫ ξ, W ξ by
        rw [hu, restrict_compl_singleton], setIntegral_union hd measurableSet_Iio hW.integrableOn
        hW.integrableOn, hNeg]
    ring
  change (∫ ξ in Ioi (0 : ℝ), W ξ) = _
  linarith

/-- In the literal scalar monopole, the physical bulk energy is half the
squared Lebesgue L² norm of the derivative on the full signed line. -/
theorem scalarMonopoleSignedAmp_energy_eq (c : Constants) (H : Harmonics) (I : Band)
    {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0)) :
    pairAmp (toEnergy c (scalarMonopoleSignedAmp c H I g))
      (toEnergy c (scalarMonopoleSignedAmp c H I g)) =
        (((∫ r, (deriv g r)^2) / 2 : ℝ) : ℂ) := by
  let E := toEnergy c (scalarMonopoleSignedAmp c H I g)
  let A := H.atMode scalarMonopoleMode 0
  let M := solid.real univ
  have hE : Amplitude E := scalarMonopoleSignedAmp_energy c H I hg
  have hET (k : Space3) (i j : Axis) : E k (tt i j) = 0 := by
    simp [E, toEnergy, weightedAmp]
  have hEi : Integrable (fun k => conj (E k sc) * E k sc) :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hE.1 sc)).integrable_mul (hE.1 sc))
  have hA : A^2 * M = 1 := by
    have h := H.orthogonal scalarMonopoleMode.degree scalarMonopoleMode.degree
      scalarMonopoleMode.component scalarMonopoleMode.component
    simp only [eq_self, and_self, ite_true] at h
    change (∫ n : Angle, H.atMode scalarMonopoleMode n.val *
      H.atMode scalarMonopoleMode n.val ∂solid) = 1 at h
    simp_rw [degreeZero_harmonic_eq H] at h
    rw [integral_const, smul_eq_mul] at h
    change M * (A * A) = 1 at h
    rwa [pow_two, mul_comm]
  have hNorm (k : Space3) (hk : 0 < ‖k‖) : ‖E k sc‖^2 =
      8*A^2 * ‖transform1 g (2*‖k‖)‖^2 := by
    change ‖Real.sqrt (c.hbar * ‖k‖) • scalarMonopoleSignedAmp c H I g k sc‖^2 = _
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity [c.quantum]), signedMonopole_scalar_norm_sq c H I g hk]
    dsimp [A]
    field_simp [c.quantum.ne', hk.ne']
  let Q (ξ : ℝ) := ((ξ^2 * ‖transform1 g ξ‖^2 : ℝ) : ℂ)
  change pairAmp E E = _
  rw [gram_monopole_pair_integral hET, polar_complex hEi]
  have hRadial : (∫ p in Ioi (0 : ℝ), (p : ℂ)^2 *
      ∫ n : Angle, conj (E (p • n.val) sc) * E (p • n.val) sc ∂solid) =
        (2 : ℂ) * ∫ p in Ioi (0 : ℝ), Q (2*p) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    have hp' : 0 < p := hp
    have hTerm (n : Angle) : conj (E (p • n.val) sc) * E (p • n.val) sc =
        ((8*A^2 * ‖transform1 g (2*p)‖^2 : ℝ) : ℂ) := by
      have hn : ‖p • n.val‖ = p := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hp'.le, mul_one]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, hNorm _ (by rwa [hn]), hn]
    simp_rw [hTerm, integral_const, Complex.real_smul]
    change (p : ℂ)^2 * ((M : ℂ) * ((8*A^2 * ‖transform1 g (2*p)‖^2 : ℝ) : ℂ)) =
      (2 : ℂ) * Q (2*p)
    have hA' : (A : ℂ)^2 * (M : ℂ) = 1 := by exact_mod_cast hA
    dsimp only [Q]
    push_cast
    linear_combination (8 : ℂ) * ((p : ℂ)^2) * (‖transform1 g (2*p)‖ : ℂ)^2 * hA'
  rw [hRadial, integral_comp_mul_left_Ioi Q 0 (by norm_num : (0 : ℝ) < 2)]
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  have he := signedMonopole_frequency_deriv_energy (LineData.mk h₁ h₂ h₃ h₄ h₅ h₆)
  exact (integral_ofReal (f := fun ξ : ℝ => ξ^2 * ‖transform1 g ξ‖^2)).trans
    (congrArg ((↑) : ℝ → ℂ) he)

end QG.Scalar.Laboratory
