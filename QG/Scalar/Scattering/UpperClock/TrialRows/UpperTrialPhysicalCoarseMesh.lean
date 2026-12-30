import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEinsteinSetup

/-! The roundings use the coarse boundaries of the selected reserve mesh
in physical energy units. -/

noncomputable section
open Set Filter QG.Recognition
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel
open Canonical.CellReserve (Blocks coarseEdge)

variable {c : Constants} {M : Canonical.RadialDelay.UpperMesh}

/-- Coarse endpoints in the energy-spectrum coordinate. -/
def trialPhysicalCoarseEdge (c : Constants) (C : Blocks M) (i : ℕ) : ℝ :=
  c.mass * coarseEdge C.firstPower i

theorem trialPhysicalCoarseEdge_succ (c : Constants) (C : Blocks M) (i : ℕ) :
    trialPhysicalCoarseEdge c C (i+1) = 8 * trialPhysicalCoarseEdge c C i := by
  unfold trialPhysicalCoarseEdge coarseEdge
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, zpow_add₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_one]
  ring

/-- A single reserve start gives the lower bound and the separation needed
by the two roundings. These boundaries are exact members of the fine mesh.
The same separation pays the lower repair after the upper endpoint move. -/
theorem trialPhysicalCoarseEdge_spec (c : Constants) (C : Blocks M)
    (hFloor : 4 / c.mass ≤ C.Eres) :
    let q := trialPhysicalCoarseEdge c C
    (∀ i, 16 ≤ q i) ∧ Monotone q ∧ Tendsto q atTop atTop ∧
      (∀ i, 2 * q i ≤ q (i+1) / 2) ∧ (∀ i, q i ≤ q (i+1) - Real.exp (-q (i+1))) ∧
      ∀ i, ∃ j, q i = c.mass * M.edge j := by
  intro q
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hRec (i : ℕ) : q (i+1) = 8*q i := trialPhysicalCoarseEdge_succ c C i
  have hBound₀ : 16 ≤ q 0 := by
    have hC := mul_le_mul_of_nonneg_left C.firstUpper hm.le
    have h := (div_le_iff₀ hm).mp hFloor
    change c.mass * (4 * C.Eres) ≤ q 0 at hC
    nlinarith only [h, hC]
  have hBound (i : ℕ) : 16 ≤ q i := by
    induction i with
    | zero => exact hBound₀
    | succ i hi => rw [hRec]; linarith
  have hMono : Monotone q := monotone_nat_of_le_succ fun i => by rw [hRec]; linarith [hBound i]
  have hForm (i : ℕ) : q i = q 0 * 8^i := by
    induction i with
    | zero => simp
    | succ i hi => rw [hRec, hi, pow_succ]; ring
  refine ⟨hBound, hMono, ?_, ?_, ?_, ?_⟩
  · rw [show q = (fun i : ℕ => q 0 * 8^i) from funext hForm]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).const_mul_atTop
      (show 0 < q 0 by linarith)
  · intro i
    rw [hRec]
    linarith [hBound i]
  · intro i
    have hExp : Real.exp (-q (i+1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hBound (i+1)])
    rw [hRec] at hExp ⊢
    linarith [hBound i]
  · intro i
    obtain ⟨j, hj⟩ := C.coarseBoundaries i
    exact ⟨j, congrArg (c.mass * ·) hj.symm⟩

end QG.Scalar.Scattering
