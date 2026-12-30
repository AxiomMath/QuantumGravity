import QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz

/-! Real bilinear shear contractions for measurable masks on momentum triples. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering
open private shearScale shear_scale_pos shearMajorant shear_majorant_memLp shear_majorant_nonneg
  shear_symbol_measurable shear_symbol_bound shear_frame_norm shear_norm_le from QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
open private trialEinsteinStrongSymbol trialStrongRieszBilinear trialStrongRieszBilinear_inner
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm

set_option autoImplicit false

/-- A measurable shear multiplier taking values between zero and one. -/
structure OrbitMask where
  value : Shell 3 → ℝ
  measurable : Measurable value
  bounds : ∀ k, value k ∈ Icc 0 1

private def orbitMaskedSymbol (c : Constants) (M : OrbitMask) (k : Shell 3) (a : Spins 3) : ℂ :=
  (M.value k : ℂ) * trialEinsteinStrongSymbol c k a

private theorem orbit_mask_symbol_measurable (c : Constants) (M : OrbitMask) (a : Spins 3) :
    Measurable (fun k => orbitMaskedSymbol c M k a) :=
  M.measurable.complex_ofReal.mul (shear_symbol_measurable c a)

private theorem orbit_mask_symbol_bound (c : Constants) (M : OrbitMask) (k : Shell 3) (a : Spins 3) :
    ‖orbitMaskedSymbol c M k a‖ ≤
      if ‖k 0‖ ≤ ‖k 1‖ then shearMajorant c (k 0) else shearMajorant c (k 1) := by
  rw [orbitMaskedSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (M.bounds k).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (M.bounds k).2).trans (shear_symbol_bound c k a)

private theorem orbit_mask_spin_bound (c : Constants) (M : OrbitMask) (a : Spins 3)
    {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h) :
    Integrable (spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c M k a) f g h) ∧
      ‖∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => orbitMaskedSymbol c M k a) f g h p‖ ≤
        2 * Real.sqrt (∫ k, shearMajorant c k ^ 2) * normAmp f * normAmp g * normAmp h :=
  trialShearSpin_integrable_bound (orbit_mask_symbol_measurable c M a) (shear_majorant_memLp c)
    (shear_majorant_nonneg c) (fun k => orbit_mask_symbol_bound c M k a) (a 0) (a 1) (a 2) hf hg hh

private def orbitMaskedForm (c : Constants) (M : OrbitMask) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ :=
  trialShearStrongForm (orbit_mask_symbol_measurable c M) (shear_majorant_memLp c)
    (shear_majorant_nonneg c) (orbit_mask_symbol_bound c M)

/-- The Riesz contraction of the masked strong shear in the real frame. -/
def orbitMaskRiesz (c : Constants) (M : OrbitMask) :
    ↥realFrameSpace →L[ℝ] ↥realFrameSpace →L[ℝ] ↥realFrameSpace :=
  shearScale • trialStrongRieszBilinear (orbitMaskedForm c M)

theorem orbit_mask_riesz_inner (c : Constants) (M : OrbitMask) (u v w : realFrameSpace) :
    ⟪orbitMaskRiesz c M u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * (∑ a : Spins 3, ∫ p,
        spinTriple (a 0) (a 1) (a 2)
          (fun k => (M.value k : ℂ) * trialEinsteinStrongSymbol c k a)
          (frameRep u) (frameRep v) (frameRep w) p).re := by
  change ⟪shearScale • trialStrongRieszBilinear (orbitMaskedForm c M) u v, w⟫_ℝ = _
  refine (real_inner_smul_left (trialStrongRieszBilinear (orbitMaskedForm c M) u v) w
    shearScale).trans ?_
  erw [trialStrongRieszBilinear_inner]
  unfold orbitMaskedForm
  erw [trialShearStrongForm_apply]
  rfl

private theorem orbit_spin_sum_real_le {I : Spins 3 → ℂ} {C : ℝ} (h : ∀ a, ‖I a‖ ≤ C) :
    (∑ a, I a).re ≤ (Fintype.card (Spins 3) : ℝ) * C := by
  calc
    _ ≤ ‖∑ a, I a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ∑ a, ‖I a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Spins 3, C := Finset.sum_le_sum fun a _ => h a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem orbit_mask_riesz_bound (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (M : OrbitMask) (u v : realFrameSpace),
      ‖orbitMaskRiesz c M u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let A := 2 * Real.sqrt (∫ k, shearMajorant c k ^ 2)
  let N : ℝ := Fintype.card (Spins 3)
  let C := 1 + shearScale * (N * A)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg shear_scale_pos.le (mul_nonneg hN hA))
  refine ⟨C, hC, fun M u v => ?_⟩
  let x := orbitMaskRiesz c M u v
  let I (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => orbitMaskedSymbol c M k a) (frameRep u) (frameRep v) (frameRep x) p
  have hSpin (a : Spins 3) : ‖I a‖ ≤ A * ‖u‖ * ‖v‖ * ‖x‖ := by
    simpa only [I, A, shear_frame_norm] using (orbit_mask_spin_bound c M a
      (frameRep_real u).1 (frameRep_real v).1 (frameRep_real x).1).2
  apply shear_norm_le (mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) (norm_nonneg _))
  change ⟪orbitMaskRiesz c M u v, x⟫_ℝ ≤ _
  rw [orbit_mask_riesz_inner]
  change shearScale * (∑ a, I a).re ≤ C * ‖u‖ * ‖v‖ * ‖x‖
  calc
    _ ≤ shearScale * (N * (A * ‖u‖ * ‖v‖ * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (orbit_spin_sum_real_le hSpin) shear_scale_pos.le
    _ = (shearScale * (N * A)) * ‖u‖ * ‖v‖ * ‖x‖ := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by norm_num)

end QG.Scalar.Dynamics.Einstein
