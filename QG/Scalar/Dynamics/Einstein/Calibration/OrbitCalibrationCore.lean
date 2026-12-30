import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProject
import QG.Scalar.Fields.Newton.Spin.HighPairedJet
import QG.Scalar.Fields.Newton.Spin.HighRawStage

/-! The spin pairing at degree zero and extension of an ordered
polynomial identity through a bounded multiplier on the left. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private BandKernel.pairedPrice from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxRecDepth 8192

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {j j' d : ℕ} {start D : ℝ}

local notation "S" => completedSectors
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

def orbitCalibrationValue (P : BandKernel c j) (l r : ℝ) (f : Amp) : ℝ :=
  newtonShellValue (newtonPairedValue c (width_pos j).le P.measurable P.bound P.radius) l r f

theorem orbit_spin_zero_bound {x : Amp} (hx : Amplitude x)
    (A : NewtonSpin 0 →L[ℂ] NewtonSpin 0) :
    |2 * (⟪newtonSpinProduct 0 hx,A (newtonSpinProduct 0 hx)⟫_ℂ).re| ≤ 2*‖A‖ := by
  let v := newtonSpinProduct 0 hx
  have h₁ : ‖v‖ = 1 := by rw [newtonSpinProduct_norm,pow_zero]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  simpa only [h₁,one_mul,mul_one] using
    (norm_inner_le_norm v (A v)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg v))

variable (c) in
theorem orbit_spin_project_core (V : Unitary completedHilbert completedHilbert)
    (G T : Op completedHilbert) (A : EndJ)
    (hA : ∃ (n : ℕ) (C : ℝ), ∀ v, ‖(A v).val‖ ≤ C * ‖movingCorePower J n v‖)
    (hCoherent : ∀ {g : Amp}, Amplitude g → ∀ v : Core, v.val = completedSectors.expVec g →
      G (T (V v.val)) = G (V (A v).val)) :
    ∀ v : Core, G (T (V v.val)) = G (V (A v).val) := by
  obtain ⟨n,C,hBound⟩ := hA
  let W := V.toLinearMap.comp (movingEnergyCore J).subtype
  let Q := G.toLinearMap.comp (T.toLinearMap.comp W - W.comp A)
  have hJ : (J).nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hQ (v : Core) : ‖Q v‖ ≤ (‖G‖*(‖T‖+C))*‖movingCorePower J n v‖ := by
    have hInput := powerExpansive hJ (Nat.cast_nonneg n) (movingCorePower_graph J n v)
    change ‖G (T (V v.val) - V (A v).val)‖ ≤ _
    rw [mul_assoc,add_mul]
    refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add ((T.le_opNorm _).trans ?_) ?_)) (norm_nonneg G))
    · rw [V.norm_map]
      exact mul_le_mul_of_nonneg_left hInput (norm_nonneg T)
    · rw [V.norm_map]
      exact hBound v
  have hZero := newton_spin_core S c.quantum Q n _ hQ (by
    intro z _ v hv
    change G (T (V v.val) - V (A v).val) = 0
    rw [map_sub,hCoherent (amplitude_valid c.quantum z) v hv,sub_self])
  intro v
  exact sub_eq_zero.mp ((G.map_sub _ _).symm.trans (hZero v))

end QG.Scalar.Dynamics.Einstein
