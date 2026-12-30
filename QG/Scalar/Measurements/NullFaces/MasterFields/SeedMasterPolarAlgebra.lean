import QG.Scalar.Measurements.NullFaces.Charts.FacePolarMasterReconstruction

/-! Elimination of the two polar gauge variables before fixing the vertex constants.
The derivatives of the background are taken on the original areal chart. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2 Duo)
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Substitution of the momentum jets in the first reduced equation cancels
the pure-gauge contribution, leaving the undetermined remainder W. -/
private theorem seedMaster_wave_cancel
    {B B₁ B₁r B₁u J M S P O Or Ou K N : Block2} {D Dr : ℝ}
    {t tu T Y Yu Yr R : Duo}
    (hGauge : B₁u+B₁u = Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S) :
    let tr := J *ᵥ t + P *ᵥ Y
    let Hr := O *ᵥ Y + B₁ *ᵥ t
    let Hru := Ou *ᵥ Y + O *ᵥ Yu + B₁u *ᵥ t + B₁ *ᵥ tu
    let Hrr := Or *ᵥ Y + O *ᵥ Yr + B₁r *ᵥ t + B₁ *ᵥ tr
    let W := R - tu - S *ᵥ t + (D/2) • (P *ᵥ Y)
    (2 : ℝ) • Hru = Dr • Hr + D • Hrr + K *ᵥ (T + B *ᵥ t) +
      N *ᵥ (M *ᵥ t) + (2 : ℝ) • (B₁ *ᵥ R) →
    O *ᵥ Yu + O *ᵥ Yu = Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
      (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W := by
  intro tr Hr Hru Hrr W hEq
  have hd (X : Duo) : D • X = (D/2) • X + (D/2) • X := by
    rw [← add_smul,add_halves]
  apply sub_eq_zero.mp
  calc
    _ = ((2 : ℝ) • Hru - (Dr • Hr + D • Hrr + K *ᵥ (T + B *ᵥ t) +
          N *ᵥ (M *ᵥ t) + (2 : ℝ) • (B₁ *ᵥ R))) -
        ((B₁u+B₁u - (Dr • B₁+D • (B₁r+B₁*J)+K*B+N*M+B₁*S+B₁*S)) *ᵥ t) := by
      simp only [W,Hru,Hr,Hrr,tr,two_smul,add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,
        mulVec_sub,mulVec_smul,← mulVec_mulVec,smul_add]
      rw [hd (B₁ *ᵥ (P *ᵥ Y))]
      abel
    _ = 0 := by rw [hEq,hGauge,sub_self,sub_self,zero_mulVec,sub_zero]

/-- The radial constraint for the remainder after cancellation of the gauge jet. -/
private theorem seedMaster_remainder_cancel
    {B B₁ J Ju M S Sr P Pr Pu O D₁ E F₀ : Block2} {D Dr : ℝ}
    {t tu T Y Yu Yr R : Duo}
    (hGauge : Sr = D₁*B₁+E*B+F₀*M-Ju-S*J+J*S) :
    let d := D/2
    let tr := J *ᵥ t + P *ᵥ Y
    let tur := Ju *ᵥ t + J *ᵥ tu + Pu *ᵥ Y + P *ᵥ Yu
    let Rr := J *ᵥ R + D₁ *ᵥ (O *ᵥ Y + B₁ *ᵥ t) + E *ᵥ (T + B *ᵥ t) + F₀ *ᵥ (M *ᵥ t)
    let W := R - tu - S *ᵥ t + d • (P *ᵥ Y)
    Rr - tur - (Sr *ᵥ t + S *ᵥ tr) +
      ((Dr/2) • (P *ᵥ Y) + d • (Pr *ᵥ Y + P *ᵥ Yr)) =
      J *ᵥ W + E *ᵥ T + D₁ *ᵥ (O *ᵥ Y) -
      (Pu - d • Pr + S*P + d • (J*P)) *ᵥ Y +
      (Dr/2) • (P *ᵥ Y) - P *ᵥ Yu + d • (P *ᵥ Yr) := by
  intro d tr tur Rr W
  rw [hGauge]
  simp only [W,Rr,tur,tr,add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,mulVec_sub,mulVec_smul,
    ← mulVec_mulVec,smul_add]
  abel

/-- The two identities of char-cancelpol force the radial transport
of the defect MW − C₁T. -/
private theorem seedMaster_defect_cancel
    {B B₁ M J P Pr Pu O Or Ou S D₁ C E K : Block2} {D Dr : ℝ}
    {T Y Yu Yr W : Duo} (hMP : M*P = Bᵀ*O+Bᵀ*O)
    (hFirst : M*(Pu-(D/2) • Pr+S*P+(D/2) • (J*P)) +
      Bᵀ*((D/2) • (Or+Or)-(Ou+Ou)) + C - M*D₁*O = 0)
    (hWave :
      O *ᵥ Yu + O *ᵥ Yu = Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
      (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W) :
    let d := D/2
    let Mr := (2 : ℝ) • (Bᵀ*B₁) - Jᵀ*M - M*J
    let Cr := M*E - Bᵀ*K - Jᵀ*C
    let Wr :=
      J *ᵥ W + E *ᵥ T + D₁ *ᵥ (O *ᵥ Y) -
      (Pu - d • Pr + S*P + d • (J*P)) *ᵥ Y +
      (Dr/2) • (P *ᵥ Y) - P *ᵥ Yu + d • (P *ᵥ Yr)
    Mr *ᵥ W + M *ᵥ Wr - (Cr *ᵥ T + C *ᵥ Y) =
      -(Jᵀ *ᵥ (M *ᵥ W - C *ᵥ T)) := by
  intro d Mr Cr Wr
  have hMPv (X : Duo) : M *ᵥ (P *ᵥ X) = Bᵀ *ᵥ (O *ᵥ X) + Bᵀ *ᵥ (O *ᵥ X) := by
    rw [mulVec_mulVec,hMP,add_mulVec,← mulVec_mulVec]
  have hd (u : ℝ) (X : Duo) : u • X = (u/2) • X + (u/2) • X := by
    rw [← add_smul,add_halves]
  calc
    _ = -(Jᵀ *ᵥ (M *ᵥ W - C *ᵥ T)) +
        Bᵀ *ᵥ ((Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
          (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W) - (O *ᵥ Yu + O *ᵥ Yu)) -
        (M*(Pu-d • Pr+S*P+d • (J*P)) + Bᵀ*(d • (Or+Or)-(Ou+Ou)) + C - M*D₁*O) *ᵥ Y := by
      simp only [Mr,Cr,Wr,d,two_smul,add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,mulVec_sub,
        mulVec_smul,← mulVec_mulVec,hMPv,smul_add]
      rw [hd Dr (Bᵀ *ᵥ (O *ᵥ Y)),hd D (Bᵀ *ᵥ (Or *ᵥ Y)),hd D (Bᵀ *ᵥ (O *ᵥ Yr))]
      abel
    _ = _ := by rw [← hWave,hFirst,sub_self,mulVec_zero,zero_mulVec,add_zero,sub_zero]

/-- Once the defect vanishes, orthogonality of O gives the two-component
equation in the original polar normalization. -/
private theorem seedMaster_wave_orthogonal
    {M C B₁ K O Or Ou : Block2} {D Dr : ℝ} {T Y Yu Yr W : Duo}
    (hO : Oᵀ*O = 1) (hM : IsUnit M.det) (hDefect : M *ᵥ W - C *ᵥ T = 0)
    (hWave :
      O *ᵥ Yu + O *ᵥ Yu = Dr • (O *ᵥ Y) + D • (Or *ᵥ Y + O *ᵥ Yr) -
      (Ou *ᵥ Y + Ou *ᵥ Y) + K *ᵥ T + B₁ *ᵥ W + B₁ *ᵥ W) :
    let X := M⁻¹*C
    let A := Oᵀ*(Ou - (D/2) • Or)
    let Z := Oᵀ*(K + (2 : ℝ) • (B₁*X))
    W = X *ᵥ T ∧
    (2 : ℝ) • (Yu + A *ᵥ Y) = Dr • Y + D • Yr + Z *ᵥ T := by
  intro X A Z
  have hW : W = X *ᵥ T := by
    rw [show X = M⁻¹*C from rfl,← mulVec_mulVec,← sub_eq_zero.mp hDefect,
      mulVec_mulVec,nonsing_inv_mul _ hM,one_mulVec]
  have hI (q : Duo) : Oᵀ *ᵥ (O *ᵥ q) = q := by rw [mulVec_mulVec,hO,one_mulVec]
  refine ⟨hW,?_⟩
  have h := congrArg (fun q => Oᵀ *ᵥ q) hWave
  simp only [mulVec_add,mulVec_sub,mulVec_smul,hI,hW] at h
  rw [two_smul,add_add_add_comm,h]
  simp only [A,Z,two_smul,add_mulVec,sub_mulVec,smul_mulVec,mulVec_add,mulVec_sub,
    mulVec_smul,← mulVec_mulVec,smul_add]
  rw [show D • (Oᵀ *ᵥ (Or *ᵥ Y)) = (D/2) • (Oᵀ *ᵥ (Or *ᵥ Y)) +
      (D/2) • (Oᵀ *ᵥ (Or *ᵥ Y)) by rw [← add_smul,add_halves]]
  abel

end QG.Scalar.Laboratory
