import QG.Scalar.Fields.Newton.Readings.HighReadCurve
import QG.Scalar.Fields.Newton.Readings.HighReadRegular
import QG.Scalar.Fields.Newton.Readings.HighRegularPower
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFamily

/-! Regularity of the literal first, quadratic, and polynomial reading coefficients. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_regular_add broad_regular_mono broad_regular_smul
  from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

/-- The same coordinate witnesses give a continuous scalar reading and
regular operators with one, two, and `k` orders of graph loss, respectively.
The full degree-`k` polynomial uses the fixed scale `ε`. -/
theorem HighReadCurve.smooth {d : ℕ} {L r K : ℝ} {w : Fin d → Space3 → ℝ}
    {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
    {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ} {B : Fin d → ℝ → EndJ}
    (h : HighReadCurve c L r w hw' I f K A B) (hI : IsCompact I)
    (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) :
    let x (s : ℝ) (j : Fin d) := newtonReading (f s) L r (w j)
    ContinuousOn (fun s => g (x s)) I ∧
      BroadRegular Jc I 1 (fun s => newtonReadLayer g (x s) (fun j => B j s) 1) ∧
      BroadRegular Jc I 2 (fun s =>
        newtonReadLayer g (x s) A 1 + newtonReadLayer g (x s) (fun j => B j s) 2) ∧
      ∀ (ε : ℂ) (k : ℕ), BroadRegular Jc I k (fun s =>
        newtonReadPolynomial g (x s) (fun j => ε • B j s + ε^2 • A j) k) := by
  intro x
  have hJ : (Jc).nonnegative := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hA (j : Fin d) : BroadRegular Jc I 1 (fun _ => A j) := by
    refine ⟨fun _ => continuousOn_const, fun m => ⟨max 0 K, le_max_left _ _, fun s hs => ?_⟩⟩
    exact movingCoreBound_mono (le_max_right _ _) (h.additiveBound j m)
  have hLayer (T : Fin d → ℝ → EndJ) (hT : ∀ j, BroadRegular Jc I 1 (T j)) :
      ∀ i, BroadRegular Jc I i (fun s => newtonReadLayer g (x s) (fun j => T j s) i) :=
    high_read_regular hJ hI hg h.centre T hT (fun j => high_regular_power hJ (hT j))
  have hBLayer := hLayer B h.regular
  have hALayer := hLayer (fun j _ => A j) hA 1
  refine ⟨hg.continuous.comp_continuousOn h.centre, hBLayer 1,
    broad_regular_add (broad_regular_mono hJ (by decide : 1 ≤ 2) hALayer) (hBLayer 2), ?_⟩
  intro ε k
  let T (j : Fin d) (s : ℝ) := ε • B j s + ε^2 • A j
  have hT (j : Fin d) : BroadRegular Jc I 1 (T j) :=
    broad_regular_add (broad_regular_smul hI continuousOn_const (h.regular j))
      (broad_regular_smul hI continuousOn_const (hA j))
  exact BroadRegular.sum (Finset.range (k+1)) (fun i hi =>
    broad_regular_mono hJ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hLayer T hT i))

end QG.Scalar.Fields
