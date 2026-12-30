import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedPair
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighMatrix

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

theorem flight_frame_screened_matrix {F : Space3 → Mat} {i j : ι → Component}
    {a : ι → Space3 → ℂ} {p : ι → ℂ}
    (hF : ∀ k ∈ sphere (0:Space3) 1, ∀ w : Fibre,
      (F k).mulVec w = flightFrameEntrySum i j a p k w)
    (m : ℕ) {k : Space3} (hk : k ≠ 0) (b c : Component) :
    let P : Mat := Matrix.of fun u v => screenCoordinate v k u
    let κ := ‖k‖⁻¹ • k
    flightFrameScreenedSymbol m i j p a k b c =
      ((‖k‖:ℂ)^m)⁻¹ * (2:ℂ)⁻¹ * (P * (F κ + (F (-κ))ᵀ) * P) b c := by
  let P : Mat := Matrix.of fun u v => screenCoordinate v k u
  let κ := ‖k‖⁻¹ • k
  change flightFrameScreenedSymbol m i j p a k b c =
    ((‖k‖ : ℂ)^m)⁻¹ * (2 : ℂ)⁻¹ * (P * (F κ + (F (-κ))ᵀ) * P) b c
  have hSphere : κ ∈ sphere (0 : Space3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [κ]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have hNegSphere : -κ ∈ sphere (0 : Space3) 1 := by
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hSphere
  have hMatrix (q : Space3) (hq : q ∈ sphere (0 : Space3) 1) :
      F q = ∑ r, Matrix.single (i r) (j r) (p r * conj (a r (-q))) := by
    apply Matrix.mulVec_injective
    funext w
    rw [hF q hq, Matrix.sum_mulVec, flightFrameEntrySum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.single_mulVec]
    rfl
  have hSingle (u v : Component) (z : ℂ) :
      (P * Matrix.single u v z * P) b c = P b u * z * P v c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · rw [Matrix.mul_single_apply_same]
    · intro w _ hw
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hw, zero_mul]
  have hScreen : (P * (F κ + (F (-κ))ᵀ) * P) b c =
      ∑ r, (P b (i r) * (p r * conj (a r (-κ))) * P (j r) c +
        P b (j r) * (p r * conj (a r κ)) * P (i r) c) := by
    rw [hMatrix κ hSphere, hMatrix (-κ) hNegSphere, Matrix.transpose_sum,
      ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.transpose_single, neg_neg, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
      hSingle, hSingle]
  rw [hScreen, mul_comm ((‖k‖ : ℂ)^m)⁻¹, mul_assoc, Finset.mul_sum]
  change (2 : ℂ)⁻¹ * (∑ r,
      (P b (i r) * (p r * conj (flightFrameAngularSymbol (a r) m (-k))) * P (j r) c +
        P b (j r) * (conj (flightFrameAngularSymbol (a r) m k) * p r) * P (i r) c)) =
    (2 : ℂ)⁻¹ * ∑ r, ((‖k‖ : ℂ)^m)⁻¹ *
      (P b (i r) * (p r * conj (a r (-κ))) * P (j r) c +
        P b (j r) * (p r * conj (a r κ)) * P (i r) c)
  apply congrArg (fun z : ℂ => (2 : ℂ)⁻¹ * z)
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [P, Matrix.of_apply, flightFrameAngularSymbol, κ, norm_neg, smul_neg,
    div_eq_mul_inv, map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  ring

end QG.Scalar.Fields
