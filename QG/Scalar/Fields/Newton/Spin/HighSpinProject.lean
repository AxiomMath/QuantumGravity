import QG.Scalar.Fields.Newton.Spin.NewtonSpinCore
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabBand

/-! The projected spin identity and removal of the broad laboratory cutoff. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (OrbitLabels orbit_lab_band)
open Scattering.RadialRegistration (base)
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A projected coherent identity with a finite joint graph bound
extends to the common joint-energy domain. -/
theorem high_spin_project_core {H : Hilbert} (S : Sectors H) (c : Constants) (a : ℝ)
    (V : Unitary H H) (T : Op H) :
    let J := S.jointEnergy c.hbar 1
    let P := (S.fock c.hbar).energy.P (Iic a)
    ∀ A : Module.End ℂ (movingEnergyCore J),
      (∃ (n : ℕ) (C : ℝ), ∀ v, ‖(A v).val‖ ≤ C*‖movingCorePower J n v‖) →
      (∀ {g : Amp}, Amplitude g → ∀ v : movingEnergyCore J, v.val = S.expVec g →
        P (T (V v.val)) = P (V (A v).val)) →
      ∀ v : movingEnergyCore J, P (T (V v.val)) = P (V (A v).val) := by
  intro J P A hA hCoherent
  obtain ⟨n, C, hBound⟩ := hA
  let E := (S.fock c.hbar).energy
  let W := V.toLinearMap.comp (movingEnergyCore J).subtype
  let Q := P.toLinearMap.comp (T.toLinearMap.comp W) - P.toLinearMap.comp (W.comp A)
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hP (u : H.E) : ‖P u‖ ≤ ‖u‖ := (fromSpectral E).toEvents.contract measurableSet_Iic u
  have hQ (v : movingEnergyCore J) : ‖Q v‖ ≤ (‖T‖+C)*‖movingCorePower J n v‖ := by
    have hInput := powerExpansive hJ (Nat.cast_nonneg n) (movingCorePower_graph J n v)
    have hLeft : ‖P (T (V v.val))‖ ≤ ‖T‖*‖movingCorePower J n v‖ := by
      refine (hP _).trans ((T.le_opNorm _).trans ?_)
      rw [V.norm_map]
      exact mul_le_mul_of_nonneg_left hInput (norm_nonneg T)
    have hRight : ‖P (V (A v).val)‖ ≤ C*‖movingCorePower J n v‖ := by
      apply (hP _).trans
      rw [V.norm_map]
      exact hBound v
    change ‖P (T (V v.val)) - P (V (A v).val)‖ ≤ _
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hLeft hRight)
  have hZero := newton_spin_core S c.quantum Q n (‖T‖+C) hQ (by
    intro z _ v hv
    change P (T (V v.val)) - P (V (A v).val) = 0
    exact sub_eq_zero.mpr (hCoherent (amplitude_valid c.quantum z) v hv))
  intro v
  exact sub_eq_zero.mp (hZero v)

/-- The laboratory column supported up to the broad upper edge absorbs
the extra cutoff, even after an operator of norm at most the large scale. -/
theorem high_spin_project_ball {c : Constants} {L R D : ℕ → ℝ}
    {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      ∀ a ≥ L n*xNorm 0 (y n)^2 + L n^(9/10:ℝ),
        ∀ U : Op completedHilbert, ‖U‖ ≤ L n →
          let P := (completedSectors.fock c.hbar).energy.P (Iic a)
          ‖(P*U*P) (V (v n)) - P (U (V (v n)))‖ ≤ (L n^k)⁻¹*D n ∧
          ‖P (V (v n)) - V (v n)‖ ≤ (L n^k)⁻¹*D n := by
  filter_upwards [orbit_lab_band hL hy h (p := ((k+1:ℕ):ℝ)) (by positivity),
    hL.eventually_ge_atTop (1:ℝ)] with n hBand hl
  intro V a ha U hU P
  let u : completedHilbert.E := V (v n)
  let d := L n*xNorm 0 (y n)^2
  let E := (completedSectors.fock c.hbar).energy
  let B := Icc (d-L n^(9/10:ℝ)) (d+L n^(9/10:ℝ))
  obtain ⟨z, hz, _, hSupport⟩ := hBand
  have hSub : B ⊆ Iic a := fun _ hzB => hzB.2.trans ha
  have hPz : P z = z := by
    change E.P B z = z at hSupport
    change E.P (Iic a) z = z
    calc
      _ = (E.P (Iic a) * E.P B) z := congrArg (E.P (Iic a)) hSupport.symm
      _ = z := by
        rw [← E.inter _ _ measurableSet_Iic (measurableSet_Icc : MeasurableSet B),
          inter_eq_right.mpr hSub, hSupport]
  have hComp := response_projection_complement (x := base c) (Iic a) measurableSet_Iic (u-z)
  rw [compl_Iic] at hComp
  change P (u-z) + E.P (Ioi a) (u-z) = u-z at hComp
  have hDiff : P u - u = - E.P (Ioi a) (u-z) := calc
    _ = P (u-z) - (u-z) := by rw [map_sub, hPz]; abel
    _ = P (u-z) - (P (u-z) + E.P (Ioi a) (u-z)) := congrArg (fun w => P (u-z)-w) hComp.symm
    _ = _ := by abel
  have hl₀ := zero_lt_one.trans_le hl
  have hTail : ‖P u-u‖ ≤ (L n^(k+1))⁻¹*D n := by
    rw [hDiff, norm_neg]
    refine ((fromSpectral E).toEvents.contract measurableSet_Ioi _).trans (hz.trans_eq ?_)
    rw [Real.rpow_neg hl₀.le, Real.rpow_natCast]
  have hScale : L n * ((L n^(k+1))⁻¹*D n) = (L n^k)⁻¹*D n := by
    rw [pow_succ, mul_inv]
    calc
      _ = (L n*(L n)⁻¹)*((L n^k)⁻¹*D n) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hl₀.ne', one_mul]
  have hTailScale : L n * ‖P u-u‖ ≤ (L n^k)⁻¹*D n :=
    (mul_le_mul_of_nonneg_left hTail hl₀.le).trans_eq hScale
  constructor
  · change ‖(P*U*P) u - P (U u)‖ ≤ _
    rw [show (P*U*P) u - P (U u) = P (U (P u-u)) by
      simp only [mul_apply_eq_comp, map_sub]]
    exact ((fromSpectral E).toEvents.contract measurableSet_Iic _).trans
      ((U.le_of_opNorm_le hU _).trans hTailScale)
  · exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans hTailScale

end QG.Scalar.Fields
