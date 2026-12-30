import QG.Scalar.Fields.Newton.Activation.NewtonJetMultiply

/-! The fourth centred power has zero coefficients through degree three. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Squaring twice uses the same common core and the same order-128
incident graph as the original column. -/
theorem NewtonSignedJet.fourth {H : Hilbert} {S : Sectors H} {c : Constants}
    {L C : ℝ} {f : Amp} {T : Op H} {t : Amp → ℝ}
    (h : NewtonSignedJet S c L f T t C) (ht : t f = 0) (hL : 1 ≤ L) :
    let J := S.jointEnergy c.hbar 1
    let V := (S.displacement (L • f)).trans (S.scaling L)
    let M := 32 * C * C
    ∀ v : movingEnergyCore J,
      ‖(T * T * (T * T)) (V v.val)‖ ≤ 32 * M * M * (L⁻¹ ^ 4 * ‖movingCorePower J 128 v‖) := by
  intro J V M v
  obtain ⟨_, U, Q, Z, bound, _, _⟩ := h
  rw [ht] at bound
  have hJ := S.joint_nonnegative c.quantum zero_le_one
  have square := bound.mul bound hJ hL
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_add] at square
  have column := (square.mul square hJ hL).error v
  simpa only [newtonJetColumn, Complex.ofReal_zero, zero_mul, mul_zero, zero_smul, smul_zero,
    add_zero, LinearMap.zero_apply, Submodule.coe_zero, map_zero, sub_zero] using column

end QG.Scalar.Fields
