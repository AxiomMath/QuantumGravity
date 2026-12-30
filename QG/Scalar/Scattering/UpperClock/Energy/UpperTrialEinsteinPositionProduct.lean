import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionDifference
import Mathlib.Tactic.Module

/-! The translated product rule for finite differences of a physical
position multiplier. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel QG.Geometry
open private positionDifference positionDifference_ae from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionDifference

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

private theorem scalarProduct_memLp {f : Space3 → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ b, |f b| ≤ B) (u : Wave) :
    MemLp (fun b => (f b : ℂ) • u b) 2 volume :=
  (Lp.memLp u).of_le_mul
    ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun b => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB b) (norm_nonneg _))

private theorem scalarProduct_norm {f : Space3 → ℝ} {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    {u w : Wave} (hw : ⇑w =ᵐ[volume] fun b => (f b : ℂ) • u b) :
    ‖w‖ ≤ B * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw] with b hb
  rw [hb, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB b) (norm_nonneg _)

private theorem positionMultiply_norm {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (u : Wave) :
    ‖trialEinsteinCenterMultiply f u‖ ≤ B * ‖u‖ :=
  scalarProduct_norm (fun b => (hf.2.2 b).1)
    ((trialEinsteinCenterMultiply_ae hf u).mono fun b hb => by
      exact hb.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _))

/-- Discrete Leibniz bound with total cost one copy of the second input
difference, two copies of the first, and one undifferentiated input.
The constants are independent of the center and the Fourier support. -/
theorem trialEinsteinCenterMultiply_second_difference {f : Space3 → ℝ} {B : ℝ}
    (hf : trialEinsteinMultiplierBound f B) (i : Axis) {h : ℝ} (hh : h ≠ 0) (u : Wave) :
    ‖positionDifference i h (positionDifference i h (trialEinsteinCenterMultiply f u))‖ ≤
      B * (‖positionDifference i h (positionDifference i h u)‖ +
        2 * ‖positionDifference i h u‖ + ‖u‖) := by
  let s : Space3 := h • axis i
  let q := trialEinsteinCenterMultiply f u
  let D := positionDifference i h
  let c : ℂ := (h : ℂ)⁻¹
  have hs : ‖s‖ = |h| := by
    dsimp [s]
    rw [norm_smul, Real.norm_eq_abs, show ‖axis i‖ = 1 by simp [axis], mul_one]
  let f₀ (b : Space3) := f (b+s+s)
  let f₁ (b : Space3) := h⁻¹ * (f (b+s+s) - f (b+s))
  let f₂ (b : Space3) := h⁻¹ ^ 2 * ((f (b+s+s) - f (b+s)) - (f (b+s) - f b))
  have hc := hf.1.continuous
  have h₀ (b : Space3) : |f₀ b| ≤ B := (hf.2.2 _).1
  have h₁ (b : Space3) : |f₁ b| ≤ B := by
    have hb := (trialEinsteinMultiplier_difference hf s (b+s)).1
    rw [hs] at hb
    change |h⁻¹ * (f (b+s+s) - f (b+s))| ≤ B
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg h))).trans_eq (by
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one])
  have h₂ (b : Space3) : |f₂ b| ≤ B := by
    have hb := (trialEinsteinMultiplier_difference hf s b).2
    rw [hs] at hb
    change |h⁻¹ ^ 2 * ((f (b+s+s) - f (b+s)) - (f (b+s) - f b))| ≤ B
    rw [abs_mul, ← pow_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_pow, mul_one])
  have m₀ : Measurable f₀ := hc.measurable.comp ((measurable_id.add_const s).add_const s)
  have m₁ : Measurable f₁ :=
    measurable_const.mul (m₀.sub (hc.measurable.comp (measurable_id.add_const s)))
  have m₂ : Measurable f₂ := measurable_const.mul
    ((m₀.sub (hc.measurable.comp (measurable_id.add_const s))).sub
      ((hc.measurable.comp (measurable_id.add_const s)).sub hc.measurable))
  let p₀ := (scalarProduct_memLp m₀ h₀ (D (D u))).toLp _
  let p₁ := (scalarProduct_memLp m₁ h₁ (D u)).toLp _
  let p₂ := (scalarProduct_memLp m₂ h₂ u).toLp _
  have r₀ : ⇑p₀ =ᵐ[volume] fun b => (f₀ b : ℂ) • D (D u) b :=
    (scalarProduct_memLp m₀ h₀ (D (D u))).coeFn_toLp
  have r₁ : ⇑p₁ =ᵐ[volume] fun b => (f₁ b : ℂ) • D u b :=
    (scalarProduct_memLp m₁ h₁ (D u)).coeFn_toLp
  have r₂ : ⇑p₂ =ᵐ[volume] fun b => (f₂ b : ℂ) • u b :=
    (scalarProduct_memLp m₂ h₂ u).coeFn_toLp
  have hShift := (measurePreserving_add_right (volume : Measure Space3) s).quasiMeasurePreserving
  have hq : ⇑q =ᵐ[volume] fun b => (f b : ℂ) • u b :=
    (trialEinsteinCenterMultiply_ae hf u).mono fun b hb =>
      hb.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  have hD (w : Wave) : ⇑(D w) =ᵐ[volume] fun b => c • (w (b+s) - w b) :=
    positionDifference_ae i h w
  have he : D (D q) = p₀ + (2 : ℂ) • p₁ + p₂ := by
    apply Lp.ext
    filter_upwards [hD (D q), hD q, hShift.ae (hD q), hD (D u), hD u, hShift.ae (hD u),
      hq, hShift.ae hq, hShift.ae (hShift.ae hq), r₀, r₁, r₂,
      Lp.coeFn_add (p₀ + (2 : ℂ) • p₁) p₂, Lp.coeFn_add p₀ ((2 : ℂ) • p₁),
      Lp.coeFn_smul (2 : ℂ) p₁]
      with b hddq hdq hdq' hddu hdu hdu' hq₀ hq₁ hq₂ hp₀ hp₁ hp₂ ha₂ ha₁ hm
    change D q (b+s) = c • (q (b+s+s) - q (b+s)) at hdq'
    change D u (b+s) = c • (u (b+s+s) - u (b+s)) at hdu'
    change q (b+s) = (f (b+s) : ℂ) • u (b+s) at hq₁
    change q (b+s+s) = (f (b+s+s) : ℂ) • u (b+s+s) at hq₂
    rw [hddq, hdq', hdq, hq₂, hq₁, hq₀, ha₂, Pi.add_apply, ha₁, Pi.add_apply, hm,
      Pi.smul_apply, hp₀, hp₁, hp₂, hddu, hdu', hdu]
    simp only [f₀, f₁, f₂, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_pow, c]
    module
  change ‖D (D q)‖ ≤ B * (‖D (D u)‖ + 2 * ‖D u‖ + ‖u‖)
  rw [he]
  have hN₀ := scalarProduct_norm h₀ r₀
  have hN₁ := scalarProduct_norm h₁ r₁
  have hN₂ := scalarProduct_norm h₂ r₂
  calc
    _ ≤ ‖p₀ + (2 : ℂ) • p₁‖ + ‖p₂‖ := norm_add_le _ _
    _ ≤ (‖p₀‖ + ‖(2 : ℂ) • p₁‖) + ‖p₂‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖p₀‖ + 2 * ‖p₁‖ + ‖p₂‖ := by
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    _ ≤ B * ‖D (D u)‖ + 2 * (B * ‖D u‖) + B * ‖u‖ :=
      add_le_add (add_le_add hN₀ (mul_le_mul_of_nonneg_left hN₁ (by norm_num))) hN₂
    _ = _ := by ring

end QG.Scalar.Scattering
