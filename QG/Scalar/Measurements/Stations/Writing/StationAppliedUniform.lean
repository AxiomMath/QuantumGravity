import QG.Scalar.Measurements.Stations.Writing.StationAppliedWorkChange

/-! The uniform work budget for per-row insertion and endpoint bounds. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 2000000

def stationWorkError (n C D δ ε : ℝ) := n*δ + n*ε*(1+C) + δ*(1+C)*((n+n*D)*(1+C))

/-- Sum the per-copy bounds and factor out the common insertion scale. -/
theorem StationCopies.workUniform {c : Constants} {x : Realized c} {K Y : Hilbert}
    {ι α : Type} [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P : StationCopies x Z) (R : Split x.H K Y) (row : α → ι) (hr : Function.Injective row)
    (G : α → ℝ → Op Y) (M : α → ℝ) (a : ℝ)
    (ha : ∀ i s, (G i s).adjoint = -G i s) (hb : ∀ i s, ‖G i s‖ ≤ M i)
    (hp : ∀ i j, i ≠ j → ∀ s t, StationEquipmentApart R (G i s) (G j t))
    (U : α → ℝ → Unitary Y Y) (hu : ∀ i, StationSolution (G i) a (U i))
    (A : α → Op Y) (hA : ∀ i j, i ≠ j → ∀ s, StationEquipmentApart R (G i s) (A j))
    (t : ℝ) (V : Unitary Y Y) {C D b δ ε : ℝ}
    (hU : StationWeylCost (originalSectors x) R (unitaryOp V) C)
    (hΔ : StationColumnChange x R ((P.common.install R).left.pull (unitaryOp V))
      (Finset.univ.toList.map (fun i => ((P.own (row i)).install R).left.pull
        (unitaryOp (U i t)))).prod δ)
    (h : ∀ i, ‖A i‖ ≤ b ∧ StationWeylCost (originalSectors x) R (A i) (b*D) ∧
      StationColumnChange x R ((P.common.install R).left.pull (A i))
        (((P.own (row i)).install R).left.pull (A i)) (b*ε)) :
    StationColumnChange x R ((P.common.install R).left.pull (pullOp V (∑ i, A i)))
      (stationCopyDrive R (P.own ∘ row) (fun i => pullOp (U i t) (A i)))
      (b*stationWorkError (Fintype.card α) C D δ ε) := by
  have hNorm : (∑ i, ‖A i‖) ≤ (Fintype.card α : ℝ) * b := by
    calc
      _ ≤ ∑ _ : α, b := Finset.sum_le_sum fun i _ => (h i).1
      _ = _ := by simp
  have hCost : StationWeylCost (originalSectors x) R (∑ i, A i) ((Fintype.card α : ℝ) * (b*D)) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (StationWeylCost.sum Finset.univ A (fun _ => b*D) (fun i _ => (h i).2.1))
  have hChange : StationColumnChange x R ((P.common.install R).left.pull (∑ i, A i))
      (stationCopyDrive R (P.own ∘ row) A) ((Fintype.card α : ℝ) * (b*ε)) := by
    simp only [map_sum, stationCopyDrive, Function.comp_apply]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (StationColumnChange.sum Finset.univ _ _ (fun _ => b*ε) (fun i _ => (h i).2.2))
  have hWork := P.workChange R row hr G M a ha hb hp U hu A hA t V hU hΔ hNorm hCost hChange
  convert hWork using 1
  unfold stationWorkError
  ring

end QG.Scalar.Measurements.Stations
