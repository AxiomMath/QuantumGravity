import QG.Scalar.Geometry.Dirichlet.DilationFourierEnvelope
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Geometry.Constraints.Momentum

/-! Infrared control of the scalar energy quotient of the exact dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Canonical.BH.RegularFlow
open private spectrum_memLp momentumSpectrum gradientSpectrum energy_eq_spectra
  from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private spatialWeight_measurable positionWeight_bound velocityWeight_bound
  from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem decay_pos {y : Amp} {m : ℕ} {B : ℝ} (h : decay y m B) :
    0 ≤ B :=
  (add_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
     (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans
    (h 0 (List.replicate m 0) List.length_replicate)

private theorem decay_position_bound {y : Amp} {m : ℕ} {B : ℝ} (h : decay y m B)
    (x : Space3) (a : List Axis) (ha : a.length = m) :
    |spatialDerivative (position y sc) a x| ≤ B / bracket x ^ (3 + m) :=
  (le_div_iff₀ (by unfold bracket; positivity)).2 <|
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans
      (h x a ha)

private theorem decay_velocity_bound {y : Amp} {m : ℕ} {B : ℝ} (h : decay y m B)
    (x : Space3) (a : List Axis) (ha : a.length = m) :
    |spatialDerivative (velocity y sc) a x| ≤ B / bracket x ^ (4 + m) :=
  (le_div_iff₀ (by unfold bracket; positivity)).2 <|
    (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))).trans
      (h x a ha)

private theorem momentum_quotient_bound {y : Amp} {B₀ B₁ : ℝ}
    (hy : SmoothEnergy y) (h₀ : decay y 0 B₀) (h₁ : decay y 1 B₁) :
    ∃ C ≥ 0, ∀ L ∈ Icc (1 / 2 : ℝ) 2, L ≠ 1 →
      ∀ᵐ k ∂(volume : Measure Space3), ‖dilationSpectrumQuotient (momentumSpectrum y) L k‖ ≤ C := by
  obtain ⟨hw, he⟩ := velocityDerivative_spectrum (m := 2) (a := []) (by decide) hy sc
  change velocity y sc = inverseReal (momentumSpectrum y) at he
  change MemLp (energyFourierWeight 2 velocityFourierWeight) 2 volume at hw
  refine dilationSpectrumQuotient_uniform (spectrum_integrable (hy 2) hw (-1) sc)
    (spectrum_memLp (hy 2) measurable_const (velocityWeight_bound (a := []) (by decide)) (-1))
    (fun k => ?_) (he ▸ velocity_smooth_order hy sc 1) (decay_pos h₀) (decay_pos h₁)
    (he ▸ fun x => decay_velocity_bound h₀ x [] rfl)
    (he ▸ fun x i => decay_velocity_bound h₁ x [i] rfl)
  simp only [momentumSpectrum, velocityFourierWeight, realMate, neg_neg, neg_one_smul,
    map_mul, map_div₀, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

private theorem gradient_quotient_bound {y : Amp} {B₁ B₂ : ℝ}
    (hy : SmoothEnergy y) (h₁ : decay y 1 B₁) (h₂ : decay y 2 B₂) (i : Axis) :
    ∃ C ≥ 0, ∀ L ∈ Icc (1 / 2 : ℝ) 2, L ≠ 1 →
      ∀ᵐ k ∂(volume : Measure Space3), ‖dilationSpectrumQuotient (gradientSpectrum y i) L k‖ ≤ C := by
  obtain ⟨hw, he⟩ := positionDerivative_spectrum (m := 3) (a := [i]) (by simp) hy sc
  change partialD (position y sc) i = inverseReal (gradientSpectrum y i) at he
  have hm : Measurable positionFourierWeight := by unfold positionFourierWeight; fun_prop
  refine dilationSpectrumQuotient_uniform (spectrum_integrable (hy 3) hw 1 sc)
    (spectrum_memLp (hy 2) (spatialWeight_measurable [i] hm)
      (positionWeight_bound (a := [i]) (by simp) (by simp)) 1) (fun k => ?_)
    (he ▸ QG.Geometry.partialD_smooth (position_smooth_order hy sc 2) i)
    (decay_pos h₁) (decay_pos h₂)
    (he ▸ fun x => decay_position_bound h₁ x [i] rfl)
    (he ▸ fun x j => decay_position_bound h₂ x [j, i] rfl)
  simp only [gradientSpectrum, spatialWeight, List.foldr_cons, List.foldr_nil, derivWeight,
    positionFourierWeight, realMate, one_smul, neg_neg, map_mul, map_add, map_inv₀,
    PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, norm_neg, map_neg]
  ring

private theorem fluxWeight_pos_dilate (i : Axis) (k : Space3) {L : ℝ} (hL : 0 < L) :
    Dirichlet.fluxWeight i (L • k) = Dirichlet.fluxWeight i k := by
  unfold Dirichlet.fluxWeight
  rw [norm_smul, Real.norm_of_nonneg hL.le]
  change (L * k i) / (L * ‖k‖) = _
  exact mul_div_mul_left _ _ hL.ne'

private theorem energy_quotient_eq (y : Amp) (k : Space3) (hk : 0 < ‖k‖) {L : ℝ} (hL : 0 < L) :
    dilationSpectrumQuotient (fun q => y q sc) L k =
      (Complex.I / (Real.sqrt 2 : ℂ)) *
        (dilationSpectrumQuotient (momentumSpectrum y) L k -
          ∑ i : Axis, (Dirichlet.fluxWeight i k : ℂ) *
            dilationSpectrumQuotient (gradientSpectrum y i) L k) := by
  have hkL : 0 < ‖L • k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    exact mul_pos hL hk
  simp only [dilationSpectrumQuotient, Complex.real_smul]
  rw [energy_eq_spectra y k hk, energy_eq_spectra y (L • k) hkL]
  simp only [fluxWeight_pos_dilate _ _ hL]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- Uniform scalar infrared bound for the quotients of the comoving
energy orbit on a fixed continuation slice. -/
theorem scalar_energy_quotient_bounded {y : Amp} {B₀ B₁ B₂ : ℝ}
    (hy : SmoothEnergy y) (h₀ : decay y 0 B₀) (h₁ : decay y 1 B₁) (h₂ : decay y 2 B₂) :
    ∃ C ≥ 0, ∀ L ∈ Icc (1 / 2 : ℝ) 2, L ≠ 1 →
      ∀ᵐ k ∂(volume : Measure Space3), ‖dilationSpectrumQuotient (fun q => y q sc) L k‖ ≤ C := by
  obtain ⟨C₀, hC₀, hB₀⟩ := momentum_quotient_bound hy h₀ h₁
  choose C hC hB using fun i => gradient_quotient_bound hy h₁ h₂ i
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (C₀ + ∑ i, C i),
    mul_nonneg (norm_nonneg _) (add_nonneg hC₀ (Finset.sum_nonneg fun i _ => hC i)), ?_⟩
  intro L hL hLne
  filter_upwards [hB₀ L hL hLne, ae_all_iff.mpr (fun i => hB i L hL hLne),
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk hG hne
  rw [energy_quotient_eq y k (norm_pos_iff.mpr hne) (lt_of_lt_of_le (by norm_num) hL.1), norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hk ?_)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Dirichlet.fluxWeight, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg _)]
  have hcoord : |k i| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k i
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_iff₀ (norm_pos_iff.mpr hne)).2 (by simpa only [one_mul] using hcoord))).trans (hG i)

end QG.Scalar.Geometry
