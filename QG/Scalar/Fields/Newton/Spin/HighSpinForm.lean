import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJointPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHamiltonian

/-! The finite-cap spin estimate with either free or joint energy weights. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Dynamics.Radiation QG.Spectral
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} (S : Sectors H) (c : Constants)

local notation "J" => S.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "F" => (S.fock c.hbar).energy
local notation "Core" => movingEnergyCore J

/-- A symmetric spin coefficient with a common linear cap price and bounded
transfer in both energies has the corresponding two imaginary-form estimates. -/
theorem high_spin_form (p : ℕ) (hp : 1 ≤ p) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ {K : ℝ}, 0 ≤ K → ∀ T : Module.End ℂ Core,
      (∀ u v, ⟪(T u).val,v.val⟫_ℂ = ⟪u.val,(T v).val⟫_ℂ) →
      (∀ E : Spectrum H, E = J ∨ E = F → ∀ b : ℝ, 0 ≤ b →
        ∀ v : Core, E.P (Iic b) v.val = v.val →
          E.P (Iic (b+d)) (T v).val = (T v).val ∧ ‖(T v).val‖ ≤ K*(1+b)*‖v.val‖) →
      ∀ E : Spectrum H, E = J ∨ E = F → BroadImaginary J E p T (C*K) := by
  obtain ⟨C, hC, hImag⟩ := newton_cubic_imaginary_bound p hp d hd
  refine ⟨C, hC, ?_⟩
  intro K hK T hSym hCap E hE n v hv y z hy hz
  have hJ : (J).nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hNonnegative : E.nonnegative := by
    rcases hE with h | h
    · simpa only [h] using hJ
    · simpa only [h] using (S.energyScale c.quantum).nonnegative
  have hvE : E.P (Iic (n : ℝ)) v.val = v.val := by
    rcases hE with h | h
    · simpa only [h] using hv
    · rw [h]
      simpa only [one_mul, div_one] using
        newton_cubic_joint_free_cap S (h := c.hbar) (L := 1) zero_lt_one
          (by simpa only [one_mul] using hv)
  let a := (n : ℝ) + d
  have ha : 0 ≤ a := add_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hd)
  let P := (J).P (Iic a)
  have hSelf : IsSelfAdjoint P := (J).symm _ measurableSet_Iic
  have hComm (b : ℝ) : Commute P (E.P (Iic b)) := by
    rcases hE with h | h
    · rw [h]
      change (J).P (Iic a) * (J).P (Iic b) = (J).P (Iic b) * (J).P (Iic a)
      rw [← (J).inter _ _ measurableSet_Iic measurableSet_Iic,
        ← (J).inter _ _ measurableSet_Iic measurableSet_Iic, inter_comm]
    · rw [h, (S.fock c.hbar).totalEnergy (Iic b) measurableSet_Iic]
      exact shell_commute S (shellEnergy c.hbar 1) (ShellObservable.charge c.hbar)
        measurableSet_Iic (measurable_fst measurableSet_Iic)
  have hMove (b : ℝ) (u : H.E) : E.P (Iic b) (P u) = P (E.P (Iic b) u) :=
    DFunLike.congr_fun (hComm b).symm.eq u
  let X : H.E →ₗ[ℂ] Core :=
    P.toLinearMap.codRestrict Core fun u =>
      (Submodule.mem_iInf _).mpr fun m =>
        (QG.Scalar.Laboratory.newton_projected_power hJ (Nat.cast_nonneg m) ha u).choose_spec.1.1
  let D : Submodule ℂ H.E := ⊤
  let Q : D →ₗ[ℂ] H.E := P.toLinearMap.comp ((Core).subtype.comp (T.comp (X.comp D.subtype)))
  have hQ (u : D) : Q u = P (T (X u.val)).val := rfl
  have hQSym (u w : D) : ⟪Q u,(w : H.E)⟫_ℂ = ⟪(u : H.E), Q w⟫_ℂ := by
    rw [hQ, hQ, ← P.adjoint_inner_right, ← P.adjoint_inner_left, hSelf.adjoint_eq]
    exact hSym (X u.val) (X w.val)
  have hQCap (b : ℝ) (hb : 0 ≤ b) (u : D) (hu : E.P (Iic b) u.val = u.val) :
      E.P (Iic (b+d)) (Q u) = Q u ∧ ‖Q u‖ ≤ K*(1+b)*‖u.val‖ := by
    have hX : E.P (Iic b) (X u.val).val = (X u.val).val := by
      change E.P (Iic b) (P u.val) = P u.val
      rw [hMove, hu]
    obtain ⟨hOut, hBound⟩ := hCap E hE b hb (X u.val) hX
    constructor
    · rw [hQ, hMove, hOut]
    · rw [hQ]
      refine ((fromSpectral J).toEvents.contract measurableSet_Iic _).trans
        (hBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact (fromSpectral J).toEvents.contract measurableSet_Iic _
  have hPv : P v.val = v.val := by
    rw [← hv]
    exact outer_projection_of_subset J measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (le_add_of_nonneg_right (zero_le_one.trans hd))) v.val
  have hXv : X v.val = v := Subtype.ext hPv
  let w : D := ⟨v.val, Submodule.mem_top⟩
  have hRead : Q w = (T v).val := by
    rw [hQ, show w.val = v.val from rfl, hXv]
    exact (hCap J (Or.inl rfl) n (Nat.cast_nonneg n) v hv).1
  have hForm := hImag E hNonnegative D Q hQSym K hK (fun _ _ _ _ => Submodule.mem_top)
    hQCap n w hvE y z hy hz
  rwa [hRead] at hForm

end QG.Scalar.Fields
