import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary
import QG.Scalar.Measurements.Stations.Cells.StationColumnEvolution
import QG.Scalar.Measurements.Stations.Writing.StationCopyLab

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition QG.Canonical.Stations

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ} {K Y : Hilbert}

/-- The normalized Fourier branch preserves the uniform cost and column-change bounds. -/
theorem stationPilotBranch (a : Arm w L) (U : Fin a.P → Unitary x.H x.H)
    (m : Fin a.P) (R : Split x.H K Y) (P Q : StationCopy x) {M δ : ℝ}
    (h : ∀ j, let A := R.left.pull (P.J.left.pull (unitaryOp (U j)))
      let B := R.left.pull (Q.J.left.pull (unitaryOp (U j)))
      StationWeylCost (originalSectors x) R A M ∧ StationColumnChange x R A B δ) :
    let A := R.left.pull (P.J.left.pull (pilotOrdinaryBranch a U m.val))
    let B := R.left.pull (Q.J.left.pull (pilotOrdinaryBranch a U m.val))
    ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ StationWeylCost (originalSectors x) R A M ∧
      StationColumnChange x R A B δ := by
  let z (j : Fin a.P) : ℂ :=
    (a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*m.val*j.val/a.P)
  let branch (S : StationCopy x) (j : Fin a.P) :=
    R.left.pull (S.J.left.pull (unitaryOp (U j)))
  have hP : 0 < Real.sqrt (a.P : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr a.levels_positive)
  have hCoeff (j : Fin a.P) : ‖z j‖ = |a.weights j| / Real.sqrt a.P := by
    simp only [z, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg hP.le]
  have hMass : ∑ j, ‖z j‖ ≤ 1 := by
    simp_rw [hCoeff]
    rw [← Finset.sum_div, div_le_iff₀ hP, one_mul]
    simpa [sq_abs, a.normalized.1] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin a.P => |a.weights j|) (fun _ => 1)
  have hBound (D : ℝ) (hD : 0 ≤ D) : (∑ j, ‖z j‖ * D) ≤ D := by
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hD hMass
  have hNorm (S : StationCopy x) : ‖∑ j, z j • branch S j‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hMass)
    intro j _
    have hOp : ‖branch S j‖ ≤ 1 :=
      (pullNorm R.left.toOperation _).trans
        ((pullNorm S.J.left.toOperation _).trans (stationUnitaryNorm (U j)))
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hOp
  have hCost := StationWeylCost.sum Finset.univ (fun j => z j • branch P j) (fun j => ‖z j‖ * M)
    (fun j _ => (h j).1.smul (z j))
  have hChange := StationColumnChange.sum Finset.univ (fun j => z j • branch P j)
    (fun j => z j • branch Q j) (fun j => ‖z j‖ * δ) (fun j _ => (h j).2.smul (z j))
  have hBranch : pilotOrdinaryBranch a U m.val = ∑ j, z j • unitaryOp (U j) := by
    simp only [pilotOrdinaryBranch, ite_eq_left m.isLt, z]
  dsimp only
  rw [hBranch]
  simp only [map_sum, map_smul]
  exact ⟨hNorm P, hNorm Q, hCost.mono (hBound M (h m).1.1), hChange.mono (hBound δ (h m).2.1)⟩

end QG.Scalar.Measurements.Stations
