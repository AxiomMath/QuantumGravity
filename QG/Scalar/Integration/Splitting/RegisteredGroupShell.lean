import QG.Scalar.Integration.Splitting.RegisteredGroupDerivation
import QG.Scalar.Integration.Splitting.RegisteredGroupReduction

/-! Pass from physical shells with room for the product rule to the
specified, possibly much smaller, window of the Newton sum. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {N : ℕ} {c : Constants} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {U : ℝ → ℕ → Op completedHilbert}

private theorem groupShell_stable
    (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    (i : ℕ) {D L : ℝ} (hD : 0 ≤ D) (hL : D + 2 * w.C₁ + 2 * w.C₁ ≤ L) :
    let P : Op completedHilbert := (base c).F.energy.P (Iic D)
    P * w.datedShell completedSectors (U (D + 2 * w.C₁)) i =
      P * w.datedShell completedSectors (U L) i := by
  intro P
  let F := (base c).F.energy
  let Q : Op completedHilbert := F.P (Iic (D + 2 * w.C₁))
  let A (d : ℝ) := w.datedShell completedSectors (U d) i
  have hC : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hPQ : P * Q = P := by
    change F.P (Iic D) * F.P (Iic (D + 2 * w.C₁)) = F.P (Iic D)
    rw [← F.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_self_of_subset_left (Iic_subset_Iic.mpr (by linarith))]
  have hcut : Q * A L * Q = A (D + 2 * w.C₁) :=
    (groupShell_clip hU i (by linarith) hL).1
  have hleft : P * A L * Q = P * A L :=
    (groupShell_clip hU i hD (by linarith : D + 2 * w.C₁ ≤ L)).2
  change P * A (D + 2 * w.C₁) = P * A L
  rw [← hcut, ← mul_assoc, ← mul_assoc, hPQ, hleft]

/-- Every clipped shell of the common splitting trial acts in either
direction on the guarded input. The left clip stabilizes uniformly in
the incoming energy. The right clip is inserted only at the end. -/
theorem groupShell_action
    (hU : NewtonColourWindows C (ramp c) (profile c) w U)
    (out : Bool) (D : ℝ) (hD : 0 ≤ D) (i : ℕ) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (w.datedShell completedSectors (U D) i * ColourSeries.groupInput c) := by
  let P : Op completedHilbert := (base c).F.energy.P (Iic D)
  let A (d : ℝ) := w.datedShell completedSectors (U d) i
  let T := P * A (D + 2 * w.C₁)
  let G := ColourSeries.groupInput c
  have hP : FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) P :=
    groupFamilies_energy (base c) measurableSet_Iic out
  have hT : FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (T * G) := by
    apply group_guarded c out T
    intro g hg r d hd v hv hz hE
    let E := max d ((g : ℝ) * d)
    let L := max (D + 2 * w.C₁ + 2 * w.C₁) (E + (E + 2 * w.C₁))
    have hEq : T = P * A L := groupShell_stable hU i hD (le_max_left _ _)
    rw [hEq]
    have hProd := groupShell_product hU i out hg hd (le_max_left _ _ : d ≤ E)
      (le_max_right _ _) (le_max_right _ _ : E + (E + 2 * w.C₁) ≤ L) v hv hz hE
    exact hP.close hProd
  have hGP : G * P = P * G := by
    let Q : Op completedHilbert := (base c).F.number.P (Iic 4)
    have hCount : Q * P = P * Q := (number_energy_commute (base c) 4 D).eq
    change (1 - Q) * P = P * (1 - Q)
    rw [sub_mul, mul_sub, one_mul, mul_one, hCount]
  have hRead : T * P = A D := (groupShell_clip hU i hD le_rfl).1
  change FieldAction out _ _ (A D * G)
  rw [← hRead, mul_assoc, ← hGP, ← mul_assoc]
  exact hT.mul hP

end QG.Scalar.Integration.RegisteredSplitting
