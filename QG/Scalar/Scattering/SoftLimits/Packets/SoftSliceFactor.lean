import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceLocal
import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticDifference
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase

/-! Exact coefficient of the one-spectator term in the divided derivative.
The scale of the spectator in Fock space is a⁶/ℏ. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass Canonical.RadialForms
open private forward_conj_mul from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
open private jac_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private physical_eq_of_cartesian_eq from QG.Scalar.Scattering.Radial.RadialMotionActive
open private cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private fastConversion_transform_congr from QG.Scalar.Scattering.Clustering.FastConversionSpecies
open private conversion_entry_ae from QG.Scalar.Scattering.Clustering.FastConversionDilation
open private softSlice_ordered_indicator from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceLocal
open private softQuartic_ordered from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticDifference

variable {c : Constants} {x : Realized c} {a w : ℝ}

private theorem softSlice_scalar (c : Constants) (ha : 0 < a) (s : ℝ) {k : Shell 1}
    (hk : ∀ i, k i ≠ 0) :
    (coefficient 2 2 1 : ℂ) * (((c.hbar⁻¹*a^6)^3 : ℝ) : ℂ) *
      ((a * softSliceWeight c a s k) * conj (softSliceWeight c a s k)) =
        (a : ℂ) * onShell k := by
  have hc : coefficient 2 2 1 = 3 := by norm_num [Canonical.RadialForms.coefficient,Nat.factorial]
  let F := forward c.hbar s (total (a^6 • k)).1
  let d := Real.sqrt 3 / (3 * a^6 * jac c (a^6 • k))
  have hF : F * conj F = 1 := (mul_comm _ _).trans (forward_conj_mul _ _ _)
  have hj : jac c k ≠ 0 := by
    intro hz
    have hj := onShell_mul_jac_sq c hk
    rw [hz,zero_pow (by decide),mul_zero] at hj
    exact inv_ne_zero (pow_ne_zero _ c.quantum.ne') hj.symm
  have hd : 3 * (c.hbar⁻¹*a^6)^3 * d^2 = onShell k := by
    have h := onShell_mul_jac_sq c hk
    rw [show 3 * 1 = 3 by decide] at h
    dsimp only [d]
    rw [div_pow,jac_dilate c (pow_pos ha 6),pow_one,mul_pow,mul_pow,mul_pow,mul_pow,
      Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    rw [(eq_div_iff (pow_ne_zero 2 hj)).mpr h]
    field_simp [c.quantum.ne']
  rw [hc]
  change ((3 : ℝ) : ℂ) * _ * ((a * (F * (d : ℂ))) * conj (F * (d : ℂ))) = _
  rw [map_mul,Complex.conj_ofReal,← hd]
  push_cast
  linear_combination (3 * ((c.hbar : ℂ)⁻¹ * a ^ 6) ^ 3 * (a : ℂ) * d ^ 2) * hF

private theorem softSlice_smul_pv (ϑ : Cutoff) (hw : WidthValid (some w))
    {f u : Sector 2} {z : ℂ} (hf : Ordered (cartesian c f)) (hu : Ordered (cartesian c u))
    (he : f =ᵐ[volume] z • u) :
    transform ϑ (some w) f =ᵐ[volume] z • transform ϑ (some w) u := by
  refine (fastConversion_transform_congr ϑ hw hf he).trans ?_
  have h := occupationRadialTransform_smul c ϑ hw (n := 0) z hu
  rw [← cartesian_smul_sector] at h
  exact physical_eq_of_cartesian_eq h

private theorem softSlice_entry_smul (p : Packets x) (K : KernelRS 2 2)
    (u v : Sector 2) (z y : ℂ) :
    entry p K (z • u) (y • v) = (z * conj y) * entry p K u v := by
  unfold entry
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  simp only [contraction,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem softSlice_active_smul (p : Packets x) (ϑ : Cutoff) (hw : WidthValid (some w))
    (K : KernelRS 2 2) {f g u v : Sector 2} {z y : ℂ}
    (hf : Ordered (cartesian c f)) (hg : Ordered (cartesian c g))
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : f =ᵐ[volume] z • u) (he' : g =ᵐ[volume] y • v) :
    active p ϑ (some w) K f g = (z * conj y) * active p ϑ (some w) K u v := by
  unfold active
  rw [conversion_entry_ae p K he (softSlice_smul_pv ϑ hw hg hv he'),
    conversion_entry_ae p K (softSlice_smul_pv ϑ hw hf hu he) he',
    softSlice_entry_smul,softSlice_entry_smul,← mul_sub,mul_div_assoc]

theorem softSlice_factor_active (p : Packets x) (ϑ : Cutoff) (hw : WidthValid (some w))
    (K : KernelRS 2 2) (ha : 0 < a) (s : ℝ) {k : Shell 1} (hk : ∀ i, k i ≠ 0)
    {E G : Set (Shell 2)} (hE : MeasurableSet E) (hG : MeasurableSet G)
    {f g u v : Sector 2}
    (hf : Ordered (cartesian c f)) (hg : Ordered (cartesian c g))
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : E.indicator f =ᵐ[volume] ((a : ℂ) * softSliceWeight c a s k) • softSliceTimed c a s u)
    (he' : G.indicator g =ᵐ[volume] softSliceWeight c a s k • softSliceTimed c a s v) :
    (coefficient 2 2 1 : ℂ) * (((c.hbar⁻¹*a^6)^3 : ℝ) : ℂ) *
      active p ϑ (some w) K (E.indicator f) (G.indicator g) / ((a^3 : ℝ) : ℂ) =
      (onShell k : ℂ) * (active p ϑ (some w) K (softSliceTimed c a s u) (softSliceTimed c a s v) /
        ((a^2 : ℝ) : ℂ)) := by
  rw [softSlice_active_smul p ϑ hw K (softSlice_ordered_indicator hE hf)
    (softSlice_ordered_indicator hG hg) (softQuartic_ordered ha hu _) (softQuartic_ordered ha hv _)
    he he',← mul_assoc,softSlice_scalar c ha s hk]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  rfl

end QG.Scalar.Scattering
