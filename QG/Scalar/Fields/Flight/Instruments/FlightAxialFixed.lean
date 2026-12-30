import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial

/-! Fixed transverse-traceless components under the stabilizer of momentum. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRotation)
open private axisVector rotationEntry componentRotation_tt rotationEntry_contract
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private exists_orthonormalBasis_axis axialQuarter axialQuarter_apply
  screenPair screenPair_repr screenPair_symmetric screenPair_trace screenPair_transverse
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem flightScreenPair_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (T : Fibre) (u v : Space3) :
    screenPair ((componentRotation R).mulVec T) (R u) (R v) = screenPair T u v := by
  let F (i j r s : Axis) :=
    (((R u) i : ℂ) * (rotationEntry R i r : ℂ)) *
    (((R v) j : ℂ) * (rotationEntry R j s : ℂ)) * T (tt r s)
  unfold screenPair
  calc
    _ = ∑ i, ∑ j, ∑ r, ∑ s, F i j r s := by
      simp only [componentRotation_tt, Finset.sum_mul, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [F]
      ring
    _ = ∑ i, ∑ r, ∑ j, ∑ s, F i j r s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, F i j r s := Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ s, ∑ j, F i j r s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ i, ∑ j, F i j r s :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [F, ← Finset.sum_mul, ← Finset.mul_sum, rotationEntry_contract,
        Complex.ofReal_mul]
      ring

private theorem flightScreenPair_smul (T : Fibre) (a : ℝ) (u v : Space3) :
    screenPair T (a • u) v = (a : ℂ) * screenPair T u v := by
  simp only [screenPair, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem flightScreenPair_neg (T : Fibre) (u v : Space3) :
    screenPair T u (-v) = -screenPair T u v := by
  simp only [screenPair, PiLp.neg_apply, mul_neg, Complex.ofReal_neg, Finset.sum_neg_distrib]

private theorem flightScreenPair_coordinate (T : Fibre) (i j : Axis) :
    screenPair T (axisVector i) (axisVector j) = T (tt i j) := by
  unfold screenPair
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [axisVector]
    · intro l _ hl
      simp [axisVector, hl]
    · simp
  · intro l _ hl
    simp [axisVector, PiLp.single_apply, hl]
  · simp

/-- The proper rotations fixing a nonzero momentum have zero fixed space
on its transverse-traceless tensor components. -/
theorem flight_axial_fixed {k : Space3} (hk : k ≠ 0) {T : Fibre}
    (hs : Screen k T) (h : ∀ R : QG.Scalar.Binding.VacancyRotation, R.val k = k →
      (QG.Scalar.Binding.PressureFillingGateCovariance.componentRotation R.val).mulVec T = T) :
    ∀ i j, T (tt i j) = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_axis hk
  let U := (b.repr.trans axialQuarter).trans b.repr.symm
  have hU (q : Space3) : (b.repr (U q)).ofLp =
      ![b.repr q 0, -b.repr q 2, b.repr q 1] := by
    simpa only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using axialQuarter_apply (b.repr q)
  have hU0 : U (b 0) = b 0 := by
    apply b.repr.injective
    apply WithLp.ofLp_injective
    rw [hU, b.repr_self]
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hU1 : U (b 1) = b 2 := by
    apply b.repr.injective
    apply WithLp.ofLp_injective
    rw [hU, b.repr_self, b.repr_self]
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hU2 : U (b 2) = -b 1 := by
    apply b.repr.injective
    apply WithLp.ofLp_injective
    rw [hU, map_neg, b.repr_self, b.repr_self]
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hUk : U k = k := by
    have hk' : k = ‖k‖ • b 0 := by
      rw [hb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_smul]
    conv_lhs => rw [hk', map_smul, hU0]
    exact hk'.symm
  let R : QG.Scalar.Binding.VacancyRotation := ⟨U, by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hMatrix : LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap =
        !![(1 : ℝ), 0, 0; 0, 0, -1; 0, 1, 0] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change b.repr (U (b j)) i = _
      fin_cases j <;> fin_cases i <;>
        simp [hU0, hU1, hU2, b.repr_self, EuclideanSpace.single, PiLp.neg_apply]
    rw [hMatrix, Matrix.det_fin_three]
    norm_num⟩
  have hInv (u v : Space3) : screenPair T (U u) (U v) = screenPair T u v := by
    simpa only [R, h R hUk] using flightScreenPair_rotation R.val T u v
  have h0 (v : Space3) : screenPair T (b 0) v = 0 := by
    rw [hb, flightScreenPair_smul, screenPair_transverse hs, mul_zero]
  have h0' (u : Space3) : screenPair T u (b 0) = 0 := by
    rw [screenPair_symmetric hs, h0]
  have hTrace := screenPair_trace hs b
  rw [Fin.sum_univ_three, h0, zero_add] at hTrace
  have hDiag := hInv (b 1) (b 1)
  rw [hU1] at hDiag
  have h11 : screenPair T (b 1) (b 1) = 0 := by
    linear_combination (hTrace - hDiag) / 2
  have h22 : screenPair T (b 2) (b 2) = 0 := hDiag.trans h11
  have hOff := hInv (b 1) (b 2)
  rw [hU1, hU2, flightScreenPair_neg, screenPair_symmetric hs (b 2) (b 1)] at hOff
  have h12 : screenPair T (b 1) (b 2) = 0 := by
    linear_combination -hOff / 2
  have h21 : screenPair T (b 2) (b 1) = 0 := (screenPair_symmetric hs _ _).trans h12
  have hZero (i j : Axis) : screenPair T (b i) (b j) = 0 := by
    fin_cases i
    · exact h0 _
    · fin_cases j
      · exact h0' _
      · exact h11
      · exact h12
    · fin_cases j
      · exact h0' _
      · exact h21
      · exact h22
  have hPair (u v : Space3) : screenPair T u v = 0 := by
    rw [screenPair_repr b T]
    simp only [hZero, zero_mul, Finset.sum_const_zero]
  intro i j
  exact (flightScreenPair_coordinate T i j).symm.trans (hPair _ _)

end QG.Scalar.Fields
