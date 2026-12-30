import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEntry
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPull
import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! Common dilation of both packet labels and the intermediate momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Fields
open private dilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

private theorem spaceDilation_average_change (f : Space3 → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ p, (a^3 : ℝ) • f (a • p)) = ∫ p, f p := by
  have hDim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le),
    hDim, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

private theorem softMarkInput_dilate (cross : Bool) (a : ℝ) (q : Shell 2) (p : Space3) :
    softMarkInput cross (a • q) (a • p) = a • softMarkInput cross q p := by
  cases cross <;> funext i <;> fin_cases i <;> simp [softMarkInput, smul_add, smul_sub]

private theorem softMarkAngle_dilate (cross : Bool) {a : ℝ} (ha : 0 < a)
    (r s : ℝ) (q : Shell 2) (p : Space3) :
    softMarkAngle cross r s (a • q) (a • p) = softMarkAngle cross (a*r) (a*s) q p := by
  cases cross <;> simp [softMarkAngle, ← smul_add, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ha.le] <;> ring

private theorem softMark_cartesian_dilate (c : Constants) {a : ℝ} (ha : 0 < a)
    (u : Sector 2) (q : Shell 2) (σ : Equiv.Perm (Fin 2)) (i : Spins 2) :
    cartesian c (rescalePacket a u) ((a • q) ∘ σ) i =
      ((a : ℂ)^3)⁻¹ * cartesian c u (q ∘ σ) i := by
  have hPerm : (a • q) ∘ σ = a • (q ∘ σ) := rfl
  have hWeight : (a⁻¹ * Real.sqrt a⁻¹)^2 = (a ^ 3)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (inv_pos.mpr ha).le, ← pow_succ, inv_pow]
  rw [cartesian_rescale c a ha u]
  simp only [dilatedSector, hPerm, inv_smul_smul₀ ha.ne', hWeight, Complex.ofReal_inv,
    Complex.ofReal_pow]

/-- At the original dates, the change of variables leaves two powers of the
common packet scale. The rescaled entry uses the two separately scaled dates. -/
theorem softMark_dilate (cross : Bool) (X Y : SoftMarkArrow) (c : Constants)
    (D : RareGapCut) (σ τ : Equiv.Perm (Fin 2)) (i l : Spins 2) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (r s : ℝ) (u v : Sector 2) :
    softMarkEntry cross X Y c D σ τ i l j 1 r s (rescalePacket a u) (rescalePacket a v) /
      (a : ℂ)^2 = softMarkEntry cross X Y c D σ τ i l j a (a*r) (a*s) u v := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  let G (q : Shell 2) (p : Space3) : ℂ :=
    cis (softMarkAngle cross r s q p) *
      softMarkAmplitude cross X Y c D σ i j 1 (rescalePacket a u) q p
  let H (q : Shell 2) (p : Space3) : ℂ :=
    cis (softMarkAngle cross (a*r) (a*s) q p) * softMarkAmplitude cross X Y c D σ i j a u q p
  let F (q : Shell 2) : ℂ := conj (cartesian c (rescalePacket a v) (q ∘ τ) l) * ∫ p, G q p
  have hDim : Module.finrank ℝ (Shell 2) = 6 := by simp [Shell,Module.finrank_pi_fintype]
  have hInner (q : Shell 2) :
      (∫ p, G (a • q) p) = (a : ℂ)^3 * ∫ p, G (a • q) (a • p) := by
    rw [← integral_const_mul]
    simpa only [Complex.real_smul, Complex.ofReal_pow] using
      (spaceDilation_average_change (G (a • q)) ha).symm
  have hConj (q : Shell 2) :
      conj (cartesian c (rescalePacket a v) ((a • q) ∘ τ) l) =
        ((a : ℂ)^3)⁻¹ * conj (cartesian c v (q ∘ τ) l) := by
    rw [softMark_cartesian_dilate c ha, map_mul]
    simp only [map_inv₀, map_pow, Complex.conj_ofReal]
  have hScaled : ∀ᵐ q : Shell 2 ∂volume,
      (a : ℂ)^4 * (∫ p, G (a • q) (a • p)) = ∫ p, H q p := by
    filter_upwards [Measure.ae_ae_of_ae_prod (softMark_scale cross X Y c D j ha)] with q hq
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hq] with p hp
    dsimp only [G,H,softMarkAmplitude]
    rw [softMarkAngle_dilate cross ha, softMarkInput_dilate, softMark_cartesian_dilate c ha, ← hp]
    field_simp [haC]
  change (∫ q, F q) / (a : ℂ)^2 = ∫ q, conj (cartesian c v (q ∘ τ) l) * ∫ p, H q p
  rw [div_eq_iff (pow_ne_zero _ haC), ← integral_mul_const, ← dilation_average_change F ha, hDim]
  apply integral_congr_ae
  filter_upwards [hScaled] with q hq
  simp only [F, hInner, Complex.real_smul, Complex.ofReal_pow, hConj]
  rw [← hq]
  field_simp [haC]

end QG.Scalar.Scattering
