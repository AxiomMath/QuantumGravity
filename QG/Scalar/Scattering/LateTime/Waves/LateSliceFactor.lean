import QG.Scalar.Scattering.LateTime.Waves.LateSlice
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceFactor

/-! Scalar extraction from the active form and the exact spectator weight
at arbitrary occupation counts. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass Canonical.RadialForms

open private cartesian_congr from QG.Scalar.Scattering.Radial.RadialTransformMotion
open private physical_eq_of_cartesian_eq from QG.Scalar.Scattering.Radial.RadialMotionActive
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private forward_conj_mul from QG.Scalar.Scattering.Shifts.HardShiftSpectatorPhase
open private jac_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {c : Constants} {x : Realized c}

private theorem lateSliceFactor_smul_pv {n : ℕ} (hn : 2 ≤ n) (ϑ : Cutoff) {w : ℝ}
    (hw : WidthValid (some w)) {f u : Sector n} {z : ℂ}
    (hf : Ordered (cartesian c f)) (hu : Ordered (cartesian c u))
    (he : f =ᵐ[volume] z • u) :
    transform ϑ (some w) f =ᵐ[volume] z • transform ϑ (some w) u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hcongr := occupationRadialTransform_congr c ϑ hw hf
    (ordered_of_ae_eq hf (cartesian_congr c he))
    (he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)
  have hsmul := occupationRadialTransform_smul c ϑ hw (n := m) z hu
  rw [← cartesian_smul_sector] at hsmul
  exact physical_eq_of_cartesian_eq (hcongr.trans hsmul)

private theorem lateSliceFactor_entry_smul {r s : ℕ} (p : Packets x)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s)
    {f u : Sector r} {g v : Sector s} {z y : ℂ}
    (he : f =ᵐ[volume] z • u) (he' : g =ᵐ[volume] y • v) :
    entry p K f g = (z * conj y) * entry p K u v := by
  have hμ := p.coarea r s hr hs
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  unfold entry
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hL.ae he, hR.ae he'] with q hqL hqR
  simp only [contraction, hqL, hqR, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Extract the scalar from each ordered packet in both radial orders. -/
theorem late_active_smul {r s : ℕ} (p : Packets x) (ϑ : Cutoff) {w : ℝ}
    (hw : WidthValid (some w)) (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s)
    {f u : Sector r} {g v : Sector s} {z y : ℂ}
    (hf : Ordered (cartesian c f)) (hg : Ordered (cartesian c g))
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (he : f =ᵐ[volume] z • u) (he' : g =ᵐ[volume] y • v) :
    active p ϑ (some w) K f g = (z * conj y) * active p ϑ (some w) K u v := by
  unfold active
  rw [lateSliceFactor_entry_smul p hr hs K he (lateSliceFactor_smul_pv hs ϑ hw hg hv he'),
    lateSliceFactor_entry_smul p hr hs K (lateSliceFactor_smul_pv hr ϑ hw hf hu he) he',
    ← mul_sub, mul_div_assoc]

/-- The two spectator weights and the dilation volume give the on-shell density. -/
theorem late_slice_weight (c : Constants) {a : ℝ} (ha : 0 < a) (t : ℝ)
    {n : ℕ} {z : Shell n} (hz : ∀ i, z i ≠ 0) :
    (((c.hbar⁻¹*a)^(3*n) : ℝ) : ℂ) * (lateSliceWeight c a t z * conj (lateSliceWeight c a t z)) =
      (onShell z : ℂ) := by
  let F := forward c.hbar t (total (a • z)).1
  let d := a⁻¹ ^ n / jac c (a • z)
  have hF : F * conj F = 1 := (mul_comm _ _).trans (forward_conj_mul _ _ _)
  have hWeight : lateSliceWeight c a t z * conj (lateSliceWeight c a t z) = ((d ^ 2 : ℝ) : ℂ) := by
    change (F * (d : ℂ)) * conj (F * (d : ℂ)) = _
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    calc
      _ = (F * conj F) * (d : ℂ) ^ 2 := by ring
      _ = _ := by rw [hF, one_mul]
  have hJacSq : jac c (a • z) ^ 2 = a ^ n * jac c z ^ 2 := by
    rw [jac_dilate c ha, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt ha.le]
  have haN : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
  have hd : (c.hbar⁻¹ * a) ^ (3*n) * d ^ 2 = onShell z := by
    dsimp only [d]
    rw [div_pow, hJacSq, ← mul_div_assoc,
      div_eq_iff (mul_ne_zero haN (pow_ne_zero _ (jac_pos_of_legs c hz).ne')),
      mul_left_comm (onShell z), onShell_mul_jac_sq c hz]
    have hscale : a ^ (3*n) = (a ^ n) ^ 2 * a ^ n := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      _ = (c.hbar ^ (3*n))⁻¹ * a^n * ((a^n)^2 * ((a^n)⁻¹)^2) := by
        simp only [mul_pow, inv_pow, hscale]
        ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ haN, one_pow, mul_one, mul_comm]
  rw [hWeight, ← Complex.ofReal_mul, hd]

end QG.Scalar.Scattering
