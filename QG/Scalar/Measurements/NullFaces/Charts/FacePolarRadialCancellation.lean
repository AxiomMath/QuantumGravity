import QG.Scalar.Measurements.NullFaces.Charts.FacePolarTemporalCancellation

/-! Radial cancellation of the high polar master coefficients. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2)
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The two coefficient identities used in the radial cancellation in
Volume III, `sp:III:char-cancelpol`. Here `k/r²` is `m`,
`(V/r)'` is `Dr`, and `P₀` is the original scalar momentum coefficient. -/
theorem facePolar_radial_coefficients {γ a α r k Dr f fr g gr P₀ : ℝ}
    (ha : a ≠ 0) (hr : r ≠ 0) :
    let m := k/r^2
    let ν := γ*k/(a*r^4)
    let μ := fr+f/r
    let X := α*r
    let Y := a*r^2*f/2
    let Yr := a*r*f+a*r^2*fr/2
    let B : Block2 := !![X,0;Y,g]
    let B₁ : Block2 := !![α,m*X;Yr,gr+m*Y]
    let K : Block2 := !![(a-2)*m-Dr/r,0;γ*k*α*f/r,-Dr/r-a*m+γ*P₀*μ/2]
    let N : Block2 := !![-ν*α*r,0;-γ*m*f/2,-γ*μ/2]
    let D₁ : Block2 := !![0,0;0,γ*f/2]
    let D₁r : Block2 := !![0,0;0,γ*fr/2]
    let J : Block2 := !![0,m;0,0]
    let E : Block2 := !![ν*α*r,0;0,-γ*f/(2*r)]
    let F₀ : Block2 := !![-ν,0;0,0]
    let E₀ := D₁r-J*D₁-E
    let Q := K+B₁*D₁+B₁*D₁+B*E₀+B*E₀
    F₀*Bᵀ+F₀*Bᵀ = Nᵀ+E₀ ∧ Qᵀ = Q ∧ F₀ᵀ = F₀ := by
  intro m ν μ X Y Yr B B₁ K N D₁ D₁r J E F₀ E₀ Q
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [E₀,F₀,E,J,D₁r,D₁,N,B,Y,X,μ,ν,m,Matrix.transpose_apply,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero',Matrix.cons_val_succ',
        Matrix.mul_apply,Matrix.add_apply,
        Matrix.sub_apply,Fin.sum_univ_two] <;>
      field_simp [ha,hr] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q,E₀,E,J,D₁r,D₁,K,B₁,B,Yr,Y,X,μ,ν,m,Matrix.transpose_apply,
        Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero',Matrix.cons_val_succ',
        Matrix.mul_apply,
        Matrix.add_apply,Matrix.sub_apply,Fin.sum_univ_two] <;>
      field_simp [ha,hr] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Differentiate the high polar coefficient `C₁` using the momentum
law and the two reduced equations on a pure gauge. `R` is the
combination `−2 B_uᵀ + D B₁ᵀ`, and `Rr` is its radial derivative.
This form also records the cancellation of the `J_u` terms. -/
theorem facePolar_radial_cancellation
    {B Br B₁ J Ju M Mr D₁ D₁r R Rr K E N F₀ S Sr : Block2}
    (hMs : M+Mᵀ = Bᵀ*B+Bᵀ*B) (hF : F₀ᵀ = F₀)
    (hBr : Br = B₁-B*J)
    (hMr : Mr = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M-M*J)
    (hR : Rr+Jᵀ*R = -(K*B+N*M+B₁*S+B₁*S)ᵀ+(B*Ju)ᵀ+(B*Ju)ᵀ)
    (hSr : Sr = D₁*B₁+E*B+F₀*M-Ju-S*J+J*S)
    (hN : F₀*Bᵀ+F₀*Bᵀ = Nᵀ+(D₁r-J*D₁-E))
    (hQ : let E₀ := D₁r-J*D₁-E
      let Q := K+B₁*D₁+B₁*D₁+B*E₀+B*E₀
      Qᵀ = Q) :
    let G₁ := (D₁*B-S)ᵀ
    let G₁r := (D₁r*B+D₁*Br-Sr)ᵀ
    let C₁ := M*D₁+R-G₁*Bᵀ-G₁*Bᵀ
    let C₁r := Mr*D₁+M*D₁r+Rr-G₁r*Bᵀ-G₁*Brᵀ-G₁r*Bᵀ-G₁*Brᵀ
    C₁r+Jᵀ*C₁ = M*E-Bᵀ*K := by
  intro G₁ G₁r C₁ C₁r
  let E₀ := D₁r-J*D₁-E
  let Q := K+B₁*D₁+B₁*D₁+B*E₀+B*E₀
  change Qᵀ = Q at hQ
  have hG : G₁r+Jᵀ*G₁-G₁*Jᵀ = (E₀*B-F₀*M+Ju)ᵀ := by
    dsimp only [G₁r,G₁,E₀]
    rw [hSr,hBr]
    simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul]
    noncomm_ring
  have hME : M*E₀ = (Bᵀ*B+Bᵀ*B)*E₀-Mᵀ*E₀ := by
    rw [← hMs]
    noncomm_ring
  have hN₀ := congrArg (fun Z : Block2 => Mᵀ*Z) hN
  change Mᵀ*(F₀*Bᵀ+F₀*Bᵀ) = Mᵀ*(Nᵀ+E₀) at hN₀
  calc
    C₁r+Jᵀ*C₁ =
        (Mr+Jᵀ*M)*D₁+M*D₁r+(Rr+Jᵀ*R) -
          (G₁r+Jᵀ*G₁-G₁*Jᵀ)*Bᵀ-(G₁r+Jᵀ*G₁-G₁*Jᵀ)*Bᵀ-
          G₁*B₁ᵀ-G₁*B₁ᵀ := by
      dsimp only [C₁,C₁r]
      rw [hBr]
      simp only [Matrix.transpose_sub,Matrix.transpose_mul]
      noncomm_ring
    _ = M*E+M*E₀+Bᵀ*(K+B₁*D₁+B₁*D₁)-Bᵀ*K-Bᵀ*Qᵀ+
        Mᵀ*(F₀*Bᵀ+F₀*Bᵀ)-Mᵀ*Nᵀ := by
      rw [hMr,hR,hG]
      dsimp only [Q,E₀,G₁]
      simp only [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,hF]
      noncomm_ring
    _ = M*E-Bᵀ*K + (Bᵀ*Q-Bᵀ*Qᵀ) +
        (Mᵀ*(F₀*Bᵀ+F₀*Bᵀ)-Mᵀ*(Nᵀ+E₀)) := by
      rw [hME]
      dsimp only [Q]
      noncomm_ring
    _ = M*E-Bᵀ*K := by rw [hQ,hN₀,sub_self,sub_self,add_zero,add_zero]

end QG.Scalar.Laboratory
