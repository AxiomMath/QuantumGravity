import QG.Scalar.Laboratory.Dials.LabCircleComparison
import QG.Recognition.Fourier

/-! The true moved laboratory wait is the addressed dial in its own frame. -/

noncomputable section
open Set NormedSpace
namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.Timing Recognition ContinuousLinearMap

open private labCircle_rescale_selfAdjoint from QG.Scalar.Laboratory.Dials.LabCircleComparison

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
  {j : ℕ} {ε : ℝ}

theorem labMoved_adjoint_mul (B : Triangle) (S : ℝ) (X : Forty) :
    (moved x B S X).adjoint * moved x B S X = 1 := by
  let a : Four := (0, (S*c.length) • X 0)
  let V := unitaryOp (x.F.boost (B.pose X))
  let F := x.F.charge.bounded (character c.hbar a)
  have hFV : F.adjoint * F = 1 := by
    ext v
    change F.adjoint (x.F.charge.bounded (character c.hbar a) v) = v
    rw [show F.adjoint = x.F.charge.bounded (character c.hbar (-a)) by
      change (x.F.charge.bounded (character c.hbar a)).adjoint = _
      rw [boundedAdj x.F.charge (charBB c.hbar a), ← charNeg],
      boundedMul x.F.charge (charBB c.hbar (-a)) (charBB c.hbar a),
      ← charAdd, neg_add_cancel, charZero, boundedOne]
  have hVV : V.adjoint * V = 1 := by
    have h' : V.adjoint = unitaryOp (x.F.boost (B.pose X)).symm :=
      (x.F.boost (B.pose X)).adjoint_eq_symm
    rw [h']
    exact ContinuousLinearMap.ext (x.F.boost (B.pose X)).symm_apply_apply
  change (F*V).adjoint * (F*V) = 1
  rw [← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint, mul_assoc, ← mul_assoc F.adjoint F V,
    hFV, one_mul, hVV]

private theorem labConj_selfAdjoint {d V : Op x.H} (hd : IsSelfAdjoint d) :
    IsSelfAdjoint (V * d * V.adjoint) := by
  change star (V * d * star V) = V * d * star V
  rw [star_mul, star_mul, star_star, hd.star_eq, mul_assoc]

/-- The actual frame-dependent wait applies the addressed dial at the
elapsed time multiplied by the original shape cutoff. -/
theorem labLowWait_eq_moved (U : Canonical.Timing.StockBand A j ε) (X : Forty) (a : ℝ) (v : x.H.E) :
    let V := moved x U.B (physicalS j) X
    Canonical.Timing.lowWait U X a (V v) =
      V (faceClippedUnitary ((-(physicalS j)⁻¹ : ℝ) • U.d)
        (labCircle_rescale_selfAdjoint U.symmetry.1 _) (a * U.B.ζ (gram X)) v) := by
  let V := moved x U.B (physicalS j) X
  let h := -(physicalS j)⁻¹
  let K := h • U.d
  let KX := V * K * V.adjoint
  have hK : IsSelfAdjoint K := labCircle_rescale_selfAdjoint U.symmetry.1 _
  have hKX : IsSelfAdjoint KX := labConj_selfAdjoint hK
  have hV : V.adjoint * V = 1 := labMoved_adjoint_mul U.B (physicalS j) X
  have hComm (u : x.H.E) : KX (V u) = V (K u) := by
    change V (K ((V.adjoint * V) u)) = V (K u)
    rw [hV, one_apply_eq_self]
  change _ = V (faceClippedUnitary K hK (a * U.B.ζ (gram X)) v)
  rw [← faceClippedUnitary_intertwines K KX hK hKX V hComm,
    faceClippedUnitary_apply, faceClippedEvolution]
  change exp ((-Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ)) •
    (V * U.d * V.adjoint)) (V v) = _
  congr 2
  have he : KX = h • (V * U.d * V.adjoint) := by
    simp only [KX, K, mul_smul_comm, smul_mul_assoc]
  rw [he, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  simp only [h, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, neg_mul,
    mul_neg, div_eq_mul_inv]
  ring

end QG.Scalar.Laboratory
