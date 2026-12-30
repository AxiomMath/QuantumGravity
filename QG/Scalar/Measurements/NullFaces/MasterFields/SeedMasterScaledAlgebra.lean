import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator

/-! Restore the determinant, the rotation and the unscaled angular subtraction. -/

noncomputable section

open Matrix QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedMasterScaledNumerator seedMaster_scaled_numerator
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem seedMaster_scaled_unrotate {B M C K O Z Y : Block2} {a r k δ : ℝ}
    (ha : a ≠ 0) (hr : r ≠ 0) (hδ : δ ≠ 0) (hM : M.det = δ) (hO : Oᵀ * O = 1)
    (hZ : (a⁻¹*r^2) • Z = Oᵀ * (K + (2:ℝ) • (B*M⁻¹*C)))
    (hY : δ • K + k • (δ • O) + (2:ℝ) • (B*M.adjugate*C) = (a⁻¹*r^2) • Y) :
    Z + (a*k/r^2) • (1 : Block2) = δ⁻¹ • (Oᵀ*Y) := by
  have hD : δ • (B*M⁻¹*C) = B*M.adjugate*C := by
    rw [Matrix.inv_def,hM,Ring.inverse_eq_inv,mul_smul_comm,smul_mul_assoc,smul_inv_smul₀ hδ]
  have hZ' : δ • ((a⁻¹*r^2) • Z + k • (1 : Block2)) =
      Oᵀ * (δ • K + k • (δ • O) + (2:ℝ) • (B*M.adjugate*C)) := by
    rw [hZ,smul_add,← mul_smul_comm,smul_add,smul_comm δ (2:ℝ),hD]
    rw [smul_comm δ k]
    simp only [mul_add,mul_smul_comm,hO]
    abel
  have hx : a⁻¹*r^2*(a*k/r^2) = k := by field_simp [hr,ha]
  apply smul_right_injective _ (mul_ne_zero (inv_ne_zero ha) (pow_ne_zero 2 hr))
  dsimp only
  rw [smul_add,smul_smul,hx,smul_comm (a⁻¹*r^2) δ⁻¹,← mul_smul_comm]
  rw [← hY,← hZ',inv_smul_smul₀ hδ]

/-- Use the actual inverse matrix while cancelling every pole by exact
division of the numerator. -/
private theorem seedMaster_scaled_cancellation
    (a r k D t u h f L N c m v : ℝ) (O Z : Block2)
    (ha : a ≠ 0) (hr : r ≠ 0) (hD : k-D = r^2*f) (hOrth : Oᵀ * O = 1) :
    let q := a⁻¹
    let θ := r*t
    let z := q*r*u
    let w := k+q*r^2*h
    let d := w-θ*z
    let δ := d^2+z^2
    let M : Block2 := !![1+θ^2,w;2*θ*z-w,z^2]
    let B₁ : Block2 := !![1,k;2*θ+r^2*L,k*θ+z+q*r^2*N]
    let X : Block2 := !![-k+q*D,z+q*r^2*c;-q*k*D,q*r*m]
    let K : Block2 := !![(1-2*q)*k-q*(k-D),0;2*(1-2*q)*k*θ,-k+q*r^2*v]
    δ ≠ 0 →
    δ • O = !![δ-2*z^2,-2*z*d;2*z*d,δ-2*z^2] →
    (q*r^2) • Z = Oᵀ * (K + (2:ℝ) • (B₁ * M⁻¹ * X)) →
    Z + (a*k/r^2) • (1 : Block2) =
      δ⁻¹ • (Oᵀ * seedMasterScaledNumerator q r k D t u h f L N c m v) := by
  intro q θ z w d δ M B₁ X K hδ hO hZ
  have hM : M.det = δ := by simp [M,Matrix.det_fin_two,δ,d]; ring
  refine seedMaster_scaled_unrotate ha hr hδ hM hOrth hZ ?_
  rw [hO]
  exact seedMaster_scaled_numerator q r k D t u h f L N c m v hD

/-- The base and moment entries written before and after extracting the
additional powers in their second columns. -/
private theorem seedMaster_scaled_columns
    (q r k D t u h f L N Fu Gu F G γ b ku : ℝ) (hD : k-D = r^2*f) :
    let θ := r*t
    let z := q*r*u
    let w := k+q*r^2*h
    let c := ((1-2*q)*h-2*f)*θ-b*Fu+D*L-γ*F^2/4*r*u
    let m := (1-2*q)*θ*z*u-2*q*r*(b*Gu)+D*(k*t+q*u+q*r*N) -
      2*k*D*t+(k-q*γ*r^2*G*F+2*q*r*ku)*u
    (1-2*q)*w*θ - q*r^2*(b*Fu) + q*D*(2*θ+r^2*L) - k*θ + (1-γ*r^2*F^2/4)*z =
      z+q*r^2*c ∧
    (1-2*q)*θ*z^2 - 2*q^2*r^2*(b*Gu) + q*D*(k*θ+z+q*r^2*N) -
        2*q*k*D*θ + (k-q*γ*r^2*G*F+2*q*r*ku)*z = q*r*m := by
  intro θ z w c m
  constructor
  · dsimp only [c,w,z]
    linear_combination -2*q*θ*hD
  · dsimp only [m,θ,z]
    ring

end QG.Scalar.Laboratory
