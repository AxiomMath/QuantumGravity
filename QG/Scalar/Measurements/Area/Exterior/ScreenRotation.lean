import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial
import QG.Scalar.Measurements.Area.Exterior.PlaneGram

/-! A rotation through π/4 about a nonzero Cartesian momentum. -/

noncomputable section

open QG.ScalarModel QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private exists_orthonormalBasis_axis from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial

private def turnScale : ℝ := Real.sqrt (1/2)

private theorem turnScale_sq : turnScale^2 = 1/2 :=
  Real.sq_sqrt (by norm_num)

private def axialTurnLinear : Space3 →ₗ[ℝ] Space3 where
  toFun x := WithLp.toLp 2 ![x 0, turnScale * (x 1-x 2), turnScale * (x 1+x 2)]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private def axialTurnIsometry : Space3 →ₗᵢ[ℝ] Space3 where
  toLinearMap := axialTurnLinear
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change x 0 ^ 2 + (turnScale * (x 1-x 2))^2 + (turnScale * (x 1+x 2))^2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    linear_combination 2 * (x 1 ^ 2 + x 2 ^ 2) * turnScale_sq

private def axialTurn : Space3 ≃ₗᵢ[ℝ] Space3 :=
  LinearIsometryEquiv.ofSurjective axialTurnIsometry (fun y => by
    refine ⟨WithLp.toLp 2 ![y 0, turnScale * (y 1+y 2), turnScale * (y 2-y 1)], ?_⟩
    apply PiLp.ext
    intro i
    change (axialTurnLinear _).ofLp i = y i
    fin_cases i
    · rfl
    · change turnScale * (turnScale * (y 1+y 2)-turnScale * (y 2-y 1)) = y 1
      linear_combination 2 * y 1 * turnScale_sq
    · change turnScale * (turnScale * (y 1+y 2)+turnScale * (y 2-y 1)) = y 2
      linear_combination 2 * y 2 * turnScale_sq)

private theorem axialTurn_apply (x : Space3) :
    (axialTurn x).ofLp = ![x 0, turnScale * (x 1-x 2), turnScale * (x 1+x 2)] := rfl

private theorem repr_axis_momentum {k : Space3} (hk : k ≠ 0)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k) :
    b.repr k = ‖k‖ • EuclideanSpace.single (0 : Axis) (1 : ℝ) := by
  have hk' : k = ‖k‖ • b 0 := by
    rw [hb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]
  calc
    _ = ‖k‖ • b.repr (b 0) := by conv_lhs => rw [hk', map_smul]
    _ = _ := by rw [b.repr_self]

private theorem repr_planeGram {k : Space3} (hk : k ≠ 0)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k) (d : Space3) :
    planeGram k d = ‖k‖^2 * ((b.repr d 1)^2 + (b.repr d 2)^2) := by
  have hin : ⟪k, d⟫_ℝ = ‖k‖ * b.repr d 0 := by
    rw [← b.repr.inner_map_map, repr_axis_momentum hk b hb,
      real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hn : ‖d‖^2 = (b.repr d 0)^2 + (b.repr d 1)^2 + (b.repr d 2)^2 := by
    rw [← b.repr.norm_map d, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [planeGram, hin, hn]
  ring

private theorem exists_screenTurn {k : Space3} (hk : k ≠ 0) :
    ∃ (b : OrthonormalBasis Axis ℝ Space3) (J : Space3 ≃ₗᵢ[ℝ] Space3),
      b 0 = ‖k‖⁻¹ • k ∧ J k = k ∧ ∀ d : Space3,
      (b.repr (J d)).ofLp =
        ![b.repr d 0, turnScale * (b.repr d 1-b.repr d 2), turnScale * (b.repr d 1+b.repr d 2)] := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_axis hk
  let J := (b.repr.trans axialTurn).trans b.repr.symm
  have hJ (d : Space3) : (b.repr (J d)).ofLp =
      ![b.repr d 0, turnScale * (b.repr d 1-b.repr d 2), turnScale * (b.repr d 1+b.repr d 2)] := by
    simpa only [J, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using axialTurn_apply (b.repr d)
  refine ⟨b, J, hb, ?_, hJ⟩
  apply b.repr.injective
  apply WithLp.ofLp_injective
  rw [hJ, repr_axis_momentum hk b hb]
  funext i
  fin_cases i <;> simp [EuclideanSpace.single, PiLp.smul_apply]

end QG.Scalar.Measurements.Area.Exterior
