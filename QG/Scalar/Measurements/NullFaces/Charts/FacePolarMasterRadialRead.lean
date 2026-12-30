import QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialCancellation

/-! The radial matrix identity applied to differentiable coefficient functions. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2)
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem polarTranspose_hasDerivAt {F : ℝ → Block2} {F' : Block2} {r : ℝ}
    (hF : HasDerivAt F F' r) : HasDerivAt (fun s => (F s)ᵀ) F'ᵀ r := by
  let L : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hF

/-- Apply the radial cancellation to the literal differentiable
coefficient `C₁ = M D₁ − 2 B_uᵀ + D B₁ᵀ − 2G₁Bᵀ`. The two
pure-gauge equations and the mixed derivative equation appear in
their original form. -/
theorem facePolar_radial_C₁_read
    {r : ℝ} {D : ℝ → ℝ} {Dr : ℝ}
    {B Bu B₁ M D₁ S : ℝ → Block2}
    {Br Bur B₁r B₁u Mr D₁r Sr J Ju K E N F₀ : Block2}
    (hD : HasDerivAt D Dr r)
    (hB : HasDerivAt B Br r) (hBu : HasDerivAt Bu Bur r)
    (hB₁ : HasDerivAt B₁ B₁r r) (hM : HasDerivAt M Mr r)
    (hD₁ : HasDerivAt D₁ D₁r r) (hS : HasDerivAt S Sr r)
    (hB₁def : Br = B₁ r-B r*J)
    (hMixed : B₁u = Bur+Bu r*J+B r*Ju)
    (hWave : B₁u+B₁u = Dr • B₁ r+D r • (B₁r+B₁ r*J)+K*B r+N*M r+B₁ r*S r+B₁ r*S r)
    (hConstraint : Sr = D₁ r*B₁ r+E*B r+F₀*M r-Ju-S r*J+J*S r)
    (hMs : M r+(M r)ᵀ = (B r)ᵀ*B r+(B r)ᵀ*B r)
    (hMr : Mr = (B r)ᵀ*B₁ r+(B r)ᵀ*B₁ r-Jᵀ*M r-M r*J)
    (hF : F₀ᵀ = F₀)
    (hN : F₀*(B r)ᵀ+F₀*(B r)ᵀ = Nᵀ+(D₁r-J*D₁ r-E))
    (hQ : let E₀ := D₁r-J*D₁ r-E
      let Q := K+B₁ r*D₁ r+B₁ r*D₁ r+B r*E₀+B r*E₀
      Qᵀ = Q) :
    let G₁ s := (D₁ s*B s-S s)ᵀ
    let C₁ s := M s*D₁ s-(Bu s)ᵀ-(Bu s)ᵀ+D s • (B₁ s)ᵀ-
      G₁ s*(B s)ᵀ-G₁ s*(B s)ᵀ
    HasDerivAt C₁ (M r*E-(B r)ᵀ*K-Jᵀ*C₁ r) r := by
  intro G₁ C₁
  let R s := -(Bu s)ᵀ-(Bu s)ᵀ+D s • (B₁ s)ᵀ
  let Rr := -Burᵀ-Burᵀ+(Dr • (B₁ r)ᵀ+D r • B₁rᵀ)
  have hR : HasDerivAt R Rr r := by
    have hR₀ := ((polarTranspose_hasDerivAt hBu).neg.sub (polarTranspose_hasDerivAt hBu)).add
      (hD.smul (polarTranspose_hasDerivAt hB₁))
    apply hR₀.congr_deriv
    dsimp only [Rr]
    abel
  have hG := polarTranspose_hasDerivAt ((hD₁.mul hB).sub hS)
  have hprod := hG.mul (polarTranspose_hasDerivAt hB)
  have hRlaw : Rr+Jᵀ*R r =
      -(K*B r+N*M r+B₁ r*S r+B₁ r*S r)ᵀ+(B r*Ju)ᵀ+(B r*Ju)ᵀ := by
    let U := Burᵀ+Jᵀ*(Bu r)ᵀ
    let V := (B r*Ju)ᵀ
    let A := Dr • (B₁ r)ᵀ+D r • B₁rᵀ+D r • (Jᵀ*(B₁ r)ᵀ)
    let Q := (K*B r+N*M r+B₁ r*S r+B₁ r*S r)ᵀ
    have hT := congrArg (fun W : Block2 => Wᵀ) hWave
    rw [hMixed] at hT
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul,smul_add] at hT
    have hTV : U+V+(U+V) = A+Q := by
      dsimp only [U,V,A,Q]
      simp only [Matrix.transpose_add,Matrix.transpose_mul]
      calc
        _ = _ := hT
        _ = _ := by abel
    calc
      _ = A-(U+V+(U+V))+V+V := by
        dsimp only [Rr,R,A,U]
        simp only [mul_add,mul_sub,mul_neg,mul_smul_comm]
        abel
      _ = -Q+V+V := by rw [hTV]; abel
  have hC := facePolar_radial_cancellation hMs hF hB₁def hMr hRlaw hConstraint hN hQ
  have hDiff := (((hM.mul hD₁).add hR).sub hprod).sub hprod
  refine (hDiff.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with s
    change C₁ s = M s*D₁ s+R s-G₁ s*(B s)ᵀ-G₁ s*(B s)ᵀ
    dsimp only [C₁,R]
    abel
  · let G₁r := (D₁r*B r+D₁ r*Br-Sr)ᵀ
    have hCC : (Mr*D₁ r+M r*D₁r+Rr-G₁r*(B r)ᵀ-G₁ r*Brᵀ-
        G₁r*(B r)ᵀ-G₁ r*Brᵀ)+Jᵀ*(M r*D₁ r+R r-G₁ r*(B r)ᵀ-G₁ r*(B r)ᵀ) =
        M r*E-(B r)ᵀ*K := hC
    calc
      _ = Mr*D₁ r+M r*D₁r+Rr-G₁r*(B r)ᵀ-G₁ r*Brᵀ-G₁r*(B r)ᵀ-G₁ r*Brᵀ := by
        change Mr*D₁ r+M r*D₁r+Rr - (G₁r*(B r)ᵀ+G₁ r*Brᵀ) -
          (G₁r*(B r)ᵀ+G₁ r*Brᵀ) = _
        abel
      _ = _ := by
        have hEq : C₁ r = M r*D₁ r+R r-G₁ r*(B r)ᵀ-G₁ r*(B r)ᵀ := by
          dsimp only [C₁,R]
          abel
        rw [hEq]
        exact eq_sub_of_add_eq hCC

end QG.Scalar.Laboratory
