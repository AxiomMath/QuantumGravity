import QG.Scalar.Measurements.NullFaces.Charts.FacePolarTemporalCancellation

/-! The two reduced high polar equations on the residual gauge orbit. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2)
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The matrix equations for the residual gauge columns, with the
radial constraints, scalar wave and temporal Einstein equation
substituted into the derivatives. The scalar coordinates are
`f = φ_r` and `g = rφ_u`; `α` is the angular normalization
from Volume III, `sp:III:char-columns`. -/
theorem facePolar_pureGauge_coefficients
    {γ a α r k v f g fr frr ku : ℝ}
    (hγ : γ ≠ 0) (ha : a ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0)
    (hα : α^2 = a*(a-2)/γ) :
    let m := k/r^2
    let D := v/r
    let Dr := (k-D)/r
    let kr := γ/4*r*k*f^2
    let mr := kr/r^2-2*k/r^3
    let mu := ku/r^2
    let vu := ku/k*v+γ/2*g*(g-v*f)
    let μ := fr+f/r
    let μr := frr+fr/r-f/r^2
    let gr := (k*f+v*μ)/2
    let grr := (kr*f+k*fr+k*μ+v*μr)/2
    let fu := (gr-g/r)/r
    let fur := (grr-gr/r+g/r^2)/r-(gr-g/r)/r^2
    let gru := (ku*f+k*fu+vu*μ+v*(fur+fu/r))/2
    let X := α*r
    let Y := a*r^2*f/2
    let Yu := a*r^2*fu/2
    let Yr := a*r*f+a*r^2*fr/2
    let Yrr := a*f+2*a*r*fr+a*r^2*frr/2
    let Yru := a*r*fu+a*r^2*fur/2
    let W := a/γ*((a+1)*r*k-3*v)+a/4*v*r^2*f^2
    let B : Block2 := !![X,0;Y,g]
    let B₁ : Block2 := !![α,m*X;Yr,gr+m*Y]
    let B₁r : Block2 := !![0,mr*X+m*α;Yrr,grr+mr*Y+m*Yr]
    let B₁u : Block2 := !![0,mu*X;Yru,gru+mu*Y+m*Yu]
    let J : Block2 := !![0,m;0,0]
    let Ju : Block2 := !![0,mu;0,0]
    let M : Block2 := !![X^2+Y^2,W;2*Y*g-W,g^2]
    let ν := γ*k/(a*r^4)
    let K : Block2 := !![(a-2)*m-Dr/r,0;γ*k*α*f/r,-Dr/r-a*m+γ*(2*g-v*f)*μ/2]
    let N : Block2 := !![-ν*α*r,0;-γ*m*f/2,-γ*μ/2]
    let D₁ : Block2 := !![0,0;0,γ*f/2]
    let E : Block2 := !![ν*α*r,0;0,-γ*f/(2*r)]
    let F₀ : Block2 := !![-ν,0;0,0]
    let S : Block2 := !![-m*a*r/2,-m*D;a*(1+γ*r^2*f^2/4)/2,ku/k+a*r*m/2]
    let Sr : Block2 := !![-a*(mr*r+m)/2,-(mr*D+m*Dr);
      a*γ/4*(r*f^2+r^2*f*fr),γ/2*r*f*fu+a*(m+r*mr)/2]
    B₁u+B₁u = Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S ∧
      Sr = D₁*B₁+E*B+F₀*M-Ju-S*J+J*S := by
  intro m D Dr kr mr mu vu μ μr gr grr fu fur gru X Y Yu Yr Yrr Yru W B
    B₁ B₁r B₁u J Ju M ν K N D₁ E F₀ S Sr
  have hNorm : γ*α^2 = a*(a-2) := by
    rw [hα]
    field_simp [hγ]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Sr,S,F₀,E,D₁,N,K,ν,M,Ju,J,B₁u,B₁r,B₁,B,W,Yru,Yrr,Yr,Yu,Y,X,gru,fur,fu,
      grr,gr,μr,μ,vu,mu,mr,kr,Dr,D,m,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.add_apply,Matrix.sub_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_zero',Matrix.cons_val_succ',smul_eq_mul] <;>
    field_simp [hγ,ha,hr,hk] <;> ring_nf
  · linear_combination (r*γ*k*α*16) * hNorm
  · linear_combination -(r^2*k*f*16) * hNorm

end QG.Scalar.Laboratory
