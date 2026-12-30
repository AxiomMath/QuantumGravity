import QG.Scalar.Dynamics.Radiation.Counting.PulseJet
import QG.Scalar.Scattering.DatedPackets.FastShearScale
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters
import QG.Boson.Primitive

/-! The cutoff Einstein shear in the comoving momentum variables. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private cubicKernel_eq_symbol shellSymbol from QG.Boson.Symbol
open private fastShear_shell_scale from QG.Scalar.Scattering.DatedPackets.FastShearScale
open private planeTriple_ne_zero_ae from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

set_option autoImplicit false

variable {c : Constants} {L : ℝ} {f : Amp}

/-- The cutoff is evaluated at laboratory momenta, and the cubic kernel
uses the original comoving amplitude. -/
def pulseShearDensity (c : Constants) (cut : ShearCut) (L : ℝ) (f : Amp)
    (p : Space3 × Space3) : ℂ :=
  cut.weight (L⁻¹ • planeTriple p) * cubicKernel c (white c.hbar (shiftAmp f)) (planeTriple p)

def pulseShearPrimitive (c : Constants) (cut : ShearCut) (L : ℝ) (f : Amp) : ℝ :=
  (∫ p, pulseShearDensity c cut L f p).re

private theorem pulseShear_plane_smul (s : ℝ) (p : Space3 × Space3) :
    planeTriple (s • p) = s • planeTriple p := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(s • p.1) - s • p.2 = s • (-p.1 - p.2)
    rw [smul_sub, smul_neg]

private theorem pulseShear_shift_smul (s : ℝ) (g : Amp) :
    shiftAmp (s • g) = s • shiftAmp g := by
  funext k i
  by_cases hi : i = sc <;>
    simp only [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hi, ite_true, ite_false,
      Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_I] <;> ring

private theorem pulseShear_white_lab (hL : 0 < L) (f : Amp) (k : Space3) :
    white c.hbar (shiftAmp (pulseLab L f)) (L⁻¹ • k) =
      ((L : ℂ)^2) • white c.hbar (shiftAmp f) k := by
  have hscale : Real.sqrt L⁻¹ * L ^ (3/2 : ℝ) = L := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hL]
    norm_num
  have hweight : c.hbar * ‖L⁻¹ • k‖ / 2 = L⁻¹ * (c.hbar * ‖k‖ / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    ring
  funext i
  rw [pulseLab, pulseShear_shift_smul, shiftAmp_dilate]
  simp only [white, hweight, Real.sqrt_mul (inv_nonneg.mpr hL.le), Complex.ofReal_mul,
    Pi.smul_apply, Complex.real_smul, smul_eq_mul, dilate, smul_smul, mul_inv_cancel₀ hL.ne',
    one_smul]
  have hs := congrArg (fun r : ℝ => (r : ℂ)) hscale
  push_cast at hs
  linear_combination (L : ℂ) * ↑(Real.sqrt (c.hbar * ‖k‖ / 2)) * shiftAmp f k i * hs

private theorem pulseShear_kernel_lab (hL : 0 < L) (f : Amp) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) :
    cubicKernel c (white c.hbar (shiftAmp (pulseLab L f))) (L⁻¹ • k) =
      (L : ℂ)^8 * cubicKernel c (white c.hbar (shiftAmp f)) k := by
  have hk' (j : Fin 3) : (L⁻¹ • k) j ≠ 0 :=
    smul_ne_zero (inv_ne_zero hL.ne') (hk j)
  rw [cubicKernel_eq_symbol _ _ _ hk', cubicKernel_eq_symbol _ _ _ hk]
  simp only [Pi.smul_apply, pulseShear_white_lab hL]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hs := fastShear_shell_scale c (inv_pos.mpr hL) k
    (fun j => white c.hbar (shiftAmp f) (k j))
  push_cast at hs
  have hpow : (L : ℂ)^8 * (L : ℂ)⁻¹ ^ 2 = (L : ℂ)^6 := by
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  calc
    _ = ((L : ℂ)^8 * (L : ℂ)⁻¹ ^ 2) * shellSymbol c (L⁻¹ • k)
        (fun j => white c.hbar (shiftAmp f) (k j)) := by rw [hpow, ← pow_mul]
    _ = _ := by rw [mul_assoc, hs]

private theorem pulseShearDensity_lab_ae (c : Constants) (cut : ShearCut) (hL : 0 < L)
    (f : Amp) :
    (fun p : Space3 × Space3 =>
      cutDensity c cut (white c.hbar (shiftAmp (pulseLab L f))) (L⁻¹ • p)) =ᵐ[volume]
      fun p => L^8 • pulseShearDensity c cut L f p := by
  filter_upwards [planeTriple_ne_zero_ae] with p hp
  change (cut.weight (planeTriple (L⁻¹ • p)) : ℂ) *
      cubicKernel c (white c.hbar (shiftAmp (pulseLab L f))) (planeTriple (L⁻¹ • p)) =
    L^8 • pulseShearDensity c cut L f p
  rw [pulseShear_plane_smul, pulseShear_kernel_lab hL f _ hp]
  simp only [pulseShearDensity, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The comoving plane density for the installed shear is Lebesgue integrable. -/
theorem pulseShearDensity_integrable (A : Shear c) (hL : 0 < L) (hf : Amplitude f) :
    Integrable (pulseShearDensity c A.cut L f) := by
  let : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hlab := (A.integrable _ (shift_real (pulseLab_valid hL hf)).1).comp_smul
    (inv_ne_zero hL.ne')
  have hscaled := hlab.congr (pulseShearDensity_lab_ae c A.cut hL f)
  change Integrable ((L^8 : ℝ) • pulseShearDensity c A.cut L f) at hscaled
  exact (integrable_smul_iff (pow_ne_zero 8 hL.ne') _).mp hscaled

/-- The integral changes by the inverse square of the laboratory scale. -/
theorem pulseShearDensity_integral (c : Constants) (cut : ShearCut) (hL : 0 < L) (f : Amp) :
    (∫ p, pulseShearDensity c cut L f p) =
      (L^2 : ℝ)⁻¹ • ∫ p, cutDensity c cut (white c.hbar (shiftAmp (pulseLab L f))) p := by
  let : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hd : Module.finrank ℝ (Space3 × Space3) = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
  have h := integral_congr_ae (pulseShearDensity_lab_ae c cut hL f)
  rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR := (inv_pos.mpr hL).le),
    hd, inv_pow, inv_inv, integral_smul] at h
  calc
    _ = (L^8 : ℝ)⁻¹ • (L^8 • ∫ p, pulseShearDensity c cut L f p) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 8 hL.ne'), one_smul]
    _ = _ := by
      rw [← h, smul_smul, show (L^8 : ℝ)⁻¹ * L^6 = (L^2)⁻¹ by field_simp [hL.ne']]

/-- The comoving primitive is the normalized laboratory shear diagonal. -/
theorem pulseShearPrimitive_diagonal (A : Shear c) (hL : 0 < L) (hf : Amplitude f) :
    pulseShearPrimitive c A.cut L f = (L^2)⁻¹ *
      A.A (shift (pulseLab L f)) (shift (pulseLab L f)) (shift (pulseLab L f)) := by
  have h := A.diag_of_ae (white_congr c.hbar (shift_rep (pulseLab_valid hL hf)))
  rw [pulseShearPrimitive, pulseShearDensity_integral c A.cut hL f]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact congrArg ((L^2)⁻¹ * ·) h

end QG.Scalar.Dynamics.Radiation
