import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorZoom
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJet

/-! The physical weight of each ordered derivative in the exterior coordinate ball. -/

noncomputable section
open Set QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge
open private d4_exteriorZoom from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorZoom

/-- Every coordinate index supplies one factor of the common affine scale. -/
theorem exteriorD4Word_affine (f : Function4) {r : ℝ} (hr : r ≠ 0)
    (q p : Four) (L : List Index) :
    exteriorD4Word L (fun y => f (q + r • y)) p =
      r ^ L.length * exteriorD4Word L f (q + r • p) := by
  induction L generalizing p with
  | nil => simp [exteriorD4Word]
  | cons i L ih =>
    have hInner : exteriorD4Word L (fun y => f (q + r • y)) =
        r ^ L.length • (fun p => exteriorD4Word L f (q + r • p)) :=
      funext ih
    have : Invertible (r ^ L.length) := invertibleOfNonzero (pow_ne_zero _ hr)
    simp only [exteriorD4Word, hInner, List.length_cons]
    unfold d4
    rw [fderiv_const_smul_of_invertible]
    change r ^ L.length * d4 (fun y => exteriorD4Word L f (q + r • y)) i p = _
    rw [d4_exteriorZoom, pow_succ, mul_assoc]
    rfl

/-- A near-field bound of order `r⁻¹` on each rescaled derivative yields
physical decay with one further inverse length per derivative. -/
theorem exteriorD4Word_physical_of_zoom (F : Development) (t : ℝ) (x : Space3)
    (j : ReducedComponent) (L : List Index) {r : ℝ} (hr : 0 < r) (C : ℝ)
    (h : ‖exteriorD4Word L (carrierField (carrierExteriorZoom F r x) j) (t / r, 0)‖ ≤ C / r) :
    ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ C * r⁻¹ ^ (L.length + 1) := by
  have hf : carrierField (carrierExteriorZoom F r x) j =
      fun p => carrierField F j ((0,x) + r • p) := by
    cases j <;> rfl
  have hp : (0,x) + r • ((t / r,0) : Four) = (t,x) := by
    ext <;> simp [div_eq_mul_inv, mul_comm r, hr.ne']
  rw [hf, exteriorD4Word_affine _ hr.ne', hp, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hr L.length)).mp
  calc
    _ ≤ C / r := h
    _ = r ^ L.length * (C * r⁻¹ ^ (L.length + 1)) := by
      rw [pow_succ, inv_pow]
      field_simp

/-- A spatial sleeve around the observation point inherits the ordered
jet bounds from the same physical configuration and time. -/
theorem exteriorD4Word_zoom_of_physical (F : Development) (t : ℝ) (x y : Space3)
    (j : ReducedComponent) (L : List Index) {r R C : ℝ} (hr : 0 < r)
    (hR : r / 4 ≤ R)
    (h : R ^ (L.length + 1) *
      ‖exteriorD4Word L (carrierField F j) (t,x + r • y)‖ ≤ C) :
    ‖exteriorD4Word L (carrierField (carrierExteriorZoom F r x) j) (t / r,y)‖ ≤
      4 ^ (L.length + 1) * C / r := by
  have hf : carrierField (carrierExteriorZoom F r x) j =
      fun p => carrierField F j ((0,x) + r • p) := by
    cases j <;> rfl
  have hp : (0,x) + r • ((t / r,y) : Four) = (t,x + r • y) := by
    ext <;> simp [div_eq_mul_inv, mul_comm r, hr.ne']
  rw [hf, exteriorD4Word_affine _ hr.ne', hp, norm_mul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)]
  apply (le_div_iff₀ hr).mpr
  calc
    _ = 4 ^ (L.length + 1) * ((r / 4) ^ (L.length + 1) *
        ‖exteriorD4Word L (carrierField F j) (t,x + r • y)‖) := by
      have hScale : 4 * (r / 4) = r := by ring
      rw [mul_right_comm (r ^ L.length), ← pow_succ r, ← mul_assoc, ← mul_pow, hScale]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR _)
        (norm_nonneg _)).trans h) (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice
