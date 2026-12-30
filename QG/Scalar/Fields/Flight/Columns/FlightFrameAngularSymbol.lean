import QG.Scalar.Fields.Flight.Columns.FlightFrameHomogeneous
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandInstances

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

def flightFrameAngularSymbol (a : Space3 → ℂ) (n : ℕ) (k : Space3) : ℂ :=
  a (‖k‖⁻¹ • k) / (‖k‖:ℂ)^n

theorem flight_frame_angular_symbol {a : Space3 → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (n : ℕ) :
    ContDiffOn ℝ ∞ (flightFrameAngularSymbol a n) {0}ᶜ ∧
    FlightFrameHomogeneous (-(n:ℝ)) (flightFrameAngularSymbol a n) := by
  have hNorm : ContDiffOn ℝ ∞ (norm : Space3 → ℝ) {0}ᶜ :=
    fun k hk => (contDiffAt_norm ℝ (show k ≠ 0 from hk)).contDiffWithinAt
  refine ⟨?_, ?_⟩
  · have hDirection : ContDiffOn ℝ ∞ (fun k : Space3 => ‖k‖⁻¹ • k) {0}ᶜ :=
      (hNorm.inv fun k hk => norm_ne_zero_iff.mpr hk).smul contDiffOn_id
    have hDirectionMaps : MapsTo (fun k : Space3 => ‖k‖⁻¹ • k) {0}ᶜ {0}ᶜ :=
      fun k hk => smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk
    have hDen : ContDiffOn ℝ ∞ (fun k : Space3 => (‖k‖ : ℂ) ^ n) {0}ᶜ :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hNorm).pow n
    have hInvDen := hDen.fun_inv fun k hk =>
      pow_ne_zero n (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
    unfold flightFrameAngularSymbol
    simp only [div_eq_mul_inv]
    exact (ha.comp hDirection hDirectionMaps).mul hInvDen
  · intro r hr k hk
    have hScale : ‖r • k‖ = r * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hDirection : ‖r • k‖⁻¹ • (r • k) = ‖k‖⁻¹ • k := by
      rw [hScale, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    unfold flightFrameAngularSymbol
    rw [hDirection, hScale]
    simp only [Complex.ofReal_mul, mul_pow, Real.rpow_neg hr.le, Real.rpow_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, mul_inv_rev]
    ac_rfl

theorem flight_frame_half_power :
    let a := fun k : Space3 => (Real.sqrt ‖k‖ : ℂ)
    ContDiffOn ℝ ∞ a {0}ᶜ ∧ FlightFrameHomogeneous (1/2) a ∧
    ContDiffOn ℝ ∞ (fun k => (a k)⁻¹) {0}ᶜ ∧
    FlightFrameHomogeneous (-(1/2)) (fun k => (a k)⁻¹) := by
  dsimp only
  have hNorm : ContDiffOn ℝ ∞ (norm : Space3 → ℝ) {0}ᶜ :=
    fun k hk => (contDiffAt_norm ℝ (show k ≠ 0 from hk)).contDiffWithinAt
  have hSmooth : ContDiffOn ℝ ∞ (fun k : Space3 => (Real.sqrt ‖k‖ : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hNorm.sqrt fun k hk => norm_ne_zero_iff.mpr hk)
  have hNe (k : Space3) (hk : k ∈ ({0}ᶜ : Set Space3)) : (Real.sqrt ‖k‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)).ne'
  have hHom : FlightFrameHomogeneous (1 / 2) (fun k : Space3 => (Real.sqrt ‖k‖ : ℂ)) := by
    intro r hr k hk
    simp only [norm_smul, Real.norm_of_nonneg hr.le, Real.sqrt_mul hr.le,
      Complex.ofReal_mul, Complex.real_smul, Real.sqrt_eq_rpow r]
  refine ⟨hSmooth, hHom, hSmooth.fun_inv hNe, ?_⟩
  intro r hr k hk
  have he := congrArg Inv.inv (hHom r hr k hk)
  simpa only [Complex.real_smul, Real.rpow_neg hr.le, Complex.ofReal_inv, mul_inv_rev, mul_comm]
    using he

end QG.Scalar.Fields
