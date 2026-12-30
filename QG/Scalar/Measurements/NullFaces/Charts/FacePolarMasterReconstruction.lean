import QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialCancellation

/-! Coefficient identities for reversing the high polar master reduction. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2 Duo)
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The coefficient of the first radial derivative in the reconstructed
constraint vanishes. Here (d = D/2), and the (P) derivative identities
differentiate (MP = 2B^TO) in the two original coordinates. -/
theorem facePolar_reconstruct_radial_first
    {M Mu Mr B Bu Br B₁ J S D₁ P Pu Pr O Ou Or C₀ C₁ G₁ : Block2} {d : ℝ}
    (hO : O = 1+B*P) (hMP : M*P = Bᵀ*O+Bᵀ*O)
    (hMtP : Mᵀ*P = -(Bᵀ+Bᵀ))
    (hPu : M*Pu = Buᵀ*O+Buᵀ*O+Bᵀ*Ou+Bᵀ*Ou-Mu*P)
    (hPr : M*Pr = Brᵀ*O+Brᵀ*O+Bᵀ*Or+Bᵀ*Or-Mr*P)
    (hBr : Br = B₁-B*J)
    (hMr : Mr+M*J = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M)
    (hC₀ : C₀ = M*D₁-(Buᵀ+Buᵀ)+d • (B₁ᵀ+B₁ᵀ))
    (hC₁ : C₁ = C₀-G₁*Bᵀ-G₁*Bᵀ)
    (hTemporal : C₀*B+Mu-M*S-d • (Bᵀ*B₁+Bᵀ*B₁) = G₁*Mᵀ) :
    M*(Pu-d • Pr+S*P+d • (J*P))+Bᵀ*(d • (Or+Or)-(Ou+Ou))+C₁-M*D₁*O = 0 := by
  have hConnection : Jᵀ*Bᵀ*O+Jᵀ*Bᵀ*O = Jᵀ*M*P := by
    simp only [mul_assoc,hMP,mul_add]
  have hV : (Brᵀ*O+Brᵀ*O)-(Mr+M*J)*P =
      (B₁ᵀ*O+B₁ᵀ*O)-(Bᵀ*B₁+Bᵀ*B₁)*P := by
    calc
      _ = (B₁ᵀ*O+B₁ᵀ*O)-(Bᵀ*B₁+Bᵀ*B₁)*P+
          (Jᵀ*M*P-(Jᵀ*Bᵀ*O+Jᵀ*Bᵀ*O)) := by
        rw [hBr,hMr]
        simp only [Matrix.transpose_sub,Matrix.transpose_mul]
        noncomm_ring
      _ = _ := by rw [hConnection,sub_self,add_zero]
  calc
    _ = (Buᵀ*O+Buᵀ*O)-Mu*P+M*S*P+C₁-M*D₁*O -
        d • ((Brᵀ*O+Brᵀ*O)-(Mr+M*J)*P) := by
      simp only [mul_add,mul_sub,add_mul,mul_smul_comm,hPu,hPr,
        smul_add,smul_sub,mul_assoc]
      abel
    _ = -(C₀*O)+(-Mu+M*S+d • (Bᵀ*B₁+Bᵀ*B₁))*P+C₁ := by
      rw [hV,hC₀]
      simp only [add_mul,sub_mul,neg_mul,smul_mul_assoc,smul_add,smul_sub]
      abel
    _ = C₁-C₀-(C₀*B+Mu-M*S-d • (Bᵀ*B₁+Bᵀ*B₁))*P := by
      rw [hO]
      simp only [mul_add,sub_mul,smul_mul_assoc]
      noncomm_ring
    _ = 0 := by
      rw [hTemporal, mul_assoc, hMtP, hC₁]
      noncomm_ring

/-- The zero-order radial constraint is the differentiated
zero-order back-substitution (MX=C₁). -/
theorem facePolar_reconstruct_radial_zero
    {M Mr J B B₁ X Xr C₁ C₁r E K : Block2}
    (hX : M*X = C₁) (hXr : Mr*X+M*Xr = C₁r)
    (hMr : Mr+M*J = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M)
    (hRadial : C₁r+Jᵀ*C₁ = M*E-Bᵀ*K) :
    M*(Xr-J*X)+Bᵀ*(K+B₁*X+B₁*X) = M*E := by
  calc
    _ = (Mr*X+M*Xr)-(Mr+M*J)*X+Bᵀ*(K+B₁*X+B₁*X) := by noncomm_ring
    _ = (C₁r+Jᵀ*C₁)+Bᵀ*K := by
      rw [hXr,hMr,sub_mul, mul_assoc Jᵀ M X,hX]
      noncomm_ring
    _ = _ := by rw [hRadial]; abel

/-- Reverse the first reduced polar equation using the pure gauge
equation and the master equation in the original coordinates. Here
`d = D/2`, `dr = D_r/2`, and `Y = T_r`. -/
theorem facePolar_reconstruct_wave
    {O Ou Or B B₁ B₁u B₁r M J P S X K N : Block2} {d dr : ℝ}
    {T Y Yu Yr t tu : Duo}
    (hMaster : O *ᵥ Yu = (dr • O+d • Or-Ou) *ᵥ Y+d • (O *ᵥ Yr)+
      ((1/2 : ℝ) • K+B₁*X) *ᵥ T)
    (hGauge : B₁u = dr • B₁+d • (B₁r+B₁*J)+(1/2 : ℝ) • (K*B+N*M)+B₁*S) :
    let tr := J *ᵥ t+P *ᵥ Y
    let H := T+B *ᵥ t
    let n := M *ᵥ t
    let R := tu+S *ᵥ t-d • (P *ᵥ Y)+X *ᵥ T
    let Hr := O *ᵥ Y+B₁ *ᵥ t
    let Hru := Ou *ᵥ Y+O *ᵥ Yu+B₁u *ᵥ t+B₁ *ᵥ tu
    let Hrr := Or *ᵥ Y+O *ᵥ Yr+B₁r *ᵥ t+B₁ *ᵥ tr
    Hru = dr • Hr+d • Hrr+(1/2 : ℝ) • (K *ᵥ H+N *ᵥ n)+B₁ *ᵥ R := by
  intro tr H n R Hr Hru Hrr
  dsimp only [Hru,Hrr,Hr,R,H,n,tr]
  rw [hMaster,hGauge]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,mulVec_sub,mulVec_smul,
    mulVec_mulVec,smul_add]
  abel

/-- The first derivative of the moment `n = Mt` is the original
`2Bᵀ H_r − Jᵀn` after the same back-substitution. -/
theorem facePolar_reconstruct_moment
    {M Mr B B₁ J P O : Block2} {t Y : Duo}
    (hMP : M*P = Bᵀ*O+Bᵀ*O)
    (hMr : Mr+M*J = Bᵀ*B₁+Bᵀ*B₁-Jᵀ*M) :
    let tr := J *ᵥ t+P *ᵥ Y
    let Hr := O *ᵥ Y+B₁ *ᵥ t
    let n := M *ᵥ t
    Mr *ᵥ t+M *ᵥ tr = Bᵀ *ᵥ Hr+Bᵀ *ᵥ Hr-Jᵀ *ᵥ n := by
  intro tr Hr n
  have ht := congrArg (fun C : Block2 => C *ᵥ t) hMr
  calc
    _ = (Mr+M*J) *ᵥ t+(M*P) *ᵥ Y := by
      simp only [tr,mulVec_add,mulVec_mulVec,add_mulVec]
      abel
    _ = _ := by
      rw [ht,hMP]
      simp only [Hr,n,add_mulVec,sub_mulVec,mulVec_add,mulVec_mulVec]
      abel

end QG.Scalar.Laboratory
