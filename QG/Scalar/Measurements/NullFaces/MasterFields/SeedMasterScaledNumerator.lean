import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients

/-! Joint cancellation of the angular and radial poles in the high even potential. -/

noncomputable section

open Matrix QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000

/- Write q = 1/a, θ = r t, z = q r u, w = k + q r² h, k − D = r² f.
The entries L and N are the differentiated parts of the lower row of B̄₁.
In q C̄ the second column is (z + q r² c, q r m). The (1,1) entry
of the rescaled K is −k + q r² v. The following polynomial is the
numerator after taking out both q and r², before the final rotation. -/
private def seedMasterScaledNumerator (q r k D t u h f L N c m v : ℝ) : Block2 :=
  let θ := r*t
  let z := q*r*u
  let w := k+q*r^2*h
  let d := w-θ*z
  let δ := d^2+z^2
  let e := h-t*u
  let P := -h*(w-2*θ*z)-q*θ^2*u^2
  let Q := k*t^2-q*h
  let R := θ*P+q*r^2*L*u^2+N*(w-2*θ*z)
  let S := -2*h*q*θ-L*w+q*N+(k*θ+z+q*r^2*N)*t^2
  let C := -k+q*D
  !![-3*δ*f-2*k*q*u^2+2*(P*C-k*D*Q),
     2*(z*(e*d+q*u^2)+δ*c+P*(z+q*r^2*c)+r*Q*m);
     2*(θ*((D-2*k)*q*(e*(d+k)+q*u^2)-2*f*k^2)+q*D*z*e+R*C-S*k*D),
     δ*v-2*k*q*u^2+2*((t*δ+q*u*d+q*r*R)*(u+r*c)+(-k*t+q*u+r*S)*m)]

/-- Adjugate multiplication with the first two radial orders displayed. -/
private theorem seedMaster_scaled_adjugate (q r k t u h L N : ℝ) :
    let θ := r*t
    let z := q*r*u
    let w := k+q*r^2*h
    let d := w-θ*z
    let δ := d^2+z^2
    let P := -h*(w-2*θ*z)-q*θ^2*u^2
    let Q := k*t^2-q*h
    let R := θ*P+q*r^2*L*u^2+N*(w-2*θ*z)
    let S := -2*h*q*θ-L*w+q*N+(k*θ+z+q*r^2*N)*t^2
    let M : Block2 := !![1+θ^2,w;2*θ*z-w,z^2]
    let B₁ : Block2 := !![1,k;2*θ+r^2*L,k*θ+z+q*r^2*N]
    B₁ * M.adjugate =
      !![δ+q*r^2*P,r^2*Q;θ*δ+z*d+q*r^2*R,-k*θ+z+r^2*S] := by
  intro θ z w d δ P Q R S M B₁
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M,B₁,Matrix.mul_apply,Fin.sum_univ_two] <;>
    dsimp only [R,S,P,Q,δ,d,w,z,θ] <;> ring

private theorem seedMaster_scaled_product (q r k D t u d δ e f P Q R S c m v : ℝ)
    (hD : k-D = r^2*f) (hd : d-k = q*r^2*e) (hδ : δ = d^2+(q*r*u)^2) :
    let θ := r*t
    let z := q*r*u
    let B : Block2 := !![δ+q*r^2*P,r^2*Q;θ*δ+z*d+q*r^2*R,-k*θ+z+r^2*S]
    let C := -k+q*D
    let X : Block2 := !![C,z+q*r^2*c;-q*k*D,q*r*m]
    let K : Block2 := !![(1-2*q)*k-q*(k-D),0;2*(1-2*q)*k*θ,-k+q*r^2*v]
    let O : Block2 := !![δ-2*z^2,-2*z*d;2*z*d,δ-2*z^2]
    δ • K + k • O + (2:ℝ) • (B*X) =
      (q*r^2) • (!![-3*δ*f-2*k*q*u^2+2*(P*C-k*D*Q),
        2*(z*(e*d+q*u^2)+δ*c+P*(z+q*r^2*c)+r*Q*m);
        2*(θ*((D-2*k)*q*(e*(d+k)+q*u^2)-2*f*k^2)+q*D*z*e+R*C-S*k*D),
        δ*v-2*k*q*u^2+2*((t*δ+q*u*d+q*r*R)*(u+r*c)+(-k*t+q*u+r*S)*m)] : Block2) := by
  intro θ z B C X K O
  have hk : δ-k*d = q*r^2*(e*d+q*u^2) := by linear_combination hδ + d*hd
  have hkk : δ-k^2 = q*r^2*(e*(d+k)+q*u^2) := by linear_combination hδ + (d+k)*hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,C,X,K,O,smul_eq_mul,θ,z]
  · linear_combination -3*δ*q*hD
  · linear_combination 2*q*r*u*hk
  · linear_combination 2*q*r*t*(D-2*k)*hkk - 4*q*r*t*k^2*hD + 2*q^2*r*u*D*hd
  · ring

/-- Exact polynomial division for the normalized angular potential.
It is valid when either the angular parameter q or the radius vanishes. -/
private theorem seedMaster_scaled_numerator (q r k D t u h f L N c m v : ℝ)
    (hD : k-D = r^2*f) :
    let θ := r*t
    let z := q*r*u
    let w := k+q*r^2*h
    let d := w-θ*z
    let δ := d^2+z^2
    let M : Block2 := !![1+θ^2,w;2*θ*z-w,z^2]
    let B₁ : Block2 := !![1,k;2*θ+r^2*L,k*θ+z+q*r^2*N]
    let X : Block2 := !![-k+q*D,z+q*r^2*c;-q*k*D,q*r*m]
    let K : Block2 := !![(1-2*q)*k-q*(k-D),0;2*(1-2*q)*k*θ,-k+q*r^2*v]
    let O : Block2 := !![δ-2*z^2,-2*z*d;2*z*d,δ-2*z^2]
    δ • K + k • O + (2:ℝ) • (B₁*M.adjugate*X) =
      (q*r^2) • seedMasterScaledNumerator q r k D t u h f L N c m v := by
  intro θ z w d δ M B₁ X K O
  let P := -h*(w-2*θ*z)-q*θ^2*u^2
  let Q := k*t^2-q*h
  let R := θ*P+q*r^2*L*u^2+N*(w-2*θ*z)
  let S := -2*h*q*θ-L*w+q*N+(k*θ+z+q*r^2*N)*t^2
  have hd : d-k = q*r^2*(h-t*u) := by dsimp only [d,w,θ,z]; ring
  have hB : B₁*M.adjugate =
      !![δ+q*r^2*P,r^2*Q;θ*δ+z*d+q*r^2*R,-k*θ+z+r^2*S] :=
    seedMaster_scaled_adjugate q r k t u h L N
  rw [hB]
  exact seedMaster_scaled_product q r k D t u d δ (h-t*u) f P Q R S c m v hD hd rfl

end QG.Scalar.Laboratory
