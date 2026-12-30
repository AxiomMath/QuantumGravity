import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiSymbol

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

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {ι : Type} [Fintype ι]

local notation "Mat" => Matrix Component Component ℂ

open Metric
open scoped Matrix

theorem flight_frame_screened_anti {C : Space3 → Mat} {i j : ι → Component}
    {a : ι → Space3 → ℂ} {p : ι → ℂ} {n : ℕ} {r : ℝ}
    (hF : ∀ k : Space3, ∀ w : Fibre,
      (flightFrameHighMatrix (n+1) (fun y => flightFrameAntiSymbol r (C y)) k).mulVec w =
        flightFrameEntrySum i j (fun u => flightFrameAngularHigh (a u) (n+1)) p k w)
    (hD : ∀ b c, FlightFrameHomogeneous (-(n:ℝ)) (fun k => C k b c))
    (hT : ∀ k ∈ sphere (0:Space3) 1, (C (-k))ᵀ = C k)
    {k : Space3} (hk : k ≠ 0)
    (hP : let P : Mat := Matrix.of fun u v => screenCoordinate v k u
          P * C k * P = C k) (b c : Component) :
    flightFrameScreenedSymbol (n+1) i j p a k b c =
      (Complex.I * (r:ℂ) / (2 * (‖k‖:ℂ))) * C k b c := by
  let F : Space3 → Mat := fun y => flightFrameAntiSymbol r (C y)
  let P : Mat := Matrix.of fun u v => screenCoordinate v k u
  let κ := ‖k‖⁻¹ • k
  have hEntries (q : Space3) (hq : q ∈ sphere (0 : Space3) 1) (w : Fibre) :
      (F q).mulVec w = flightFrameEntrySum i j a p q w := by
    have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
    simpa only [F, flightFrameHighMatrix, flightFrameEntrySum, flightFrameAngularHigh,
      norm_neg, hn, le_refl, ite_true, inv_one, one_smul, Complex.ofReal_one, one_pow, div_one]
      using hF q w
  have hPos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hSphere : κ ∈ sphere (0 : Space3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [κ]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hPos.ne']
  have hTranspose : (F (-κ))ᵀ = F κ := by
    simp only [F, flightFrameAntiSymbol, Matrix.transpose_smul, hT κ hSphere]
  have hHom : C κ = ((‖k‖ : ℂ)^n) • C k := by
    apply Matrix.ext
    intro u v
    have hEntry := hD u v ‖k‖⁻¹ (inv_pos.mpr hPos) k hk
    change C κ u v = ((‖k‖⁻¹) ^ (-(n : ℝ)) : ℝ) • C k u v at hEntry
    rw [Real.rpow_neg (inv_nonneg.mpr hPos.le), Real.rpow_natCast, inv_pow, inv_inv] at hEntry
    simpa only [Matrix.smul_apply, ← Complex.coe_smul, Complex.ofReal_pow] using hEntry
  change P * C k * P = C k at hP
  have hScreen : flightFrameScreenedSymbol (n+1) i j p a k b c =
      ((‖k‖ : ℂ)^(n+1))⁻¹ * (2 : ℂ)⁻¹ * (P * (F κ + (F (-κ))ᵀ) * P) b c :=
    flight_frame_screened_matrix hEntries (n+1) hk b c
  have hSandwich : P * (F κ + (F (-κ))ᵀ) * P =
      (Complex.I * (r : ℂ)) • (((‖k‖ : ℂ)^n) • C k) := by
    rw [hTranspose]
    change P * ((Complex.I * (r : ℂ) / 2) • C κ + (Complex.I * (r : ℂ) / 2) • C κ) * P = _
    rw [← add_smul, show Complex.I * (r : ℂ) / 2 + Complex.I * (r : ℂ) / 2 =
      Complex.I * (r : ℂ) by ring, hHom]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hP]
  rw [hScreen, hSandwich, Matrix.smul_apply, Matrix.smul_apply, pow_succ,
    mul_inv_rev, div_eq_mul_inv, mul_inv_rev]
  simp only [smul_eq_mul]
  calc
    _ = (Complex.I * (r : ℂ)) * ((‖k‖ : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
        ((((‖k‖ : ℂ)^n)⁻¹ * (‖k‖ : ℂ)^n) * C k b c) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hPos.ne')), one_mul]

end QG.Scalar.Fields
