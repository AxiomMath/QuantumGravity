import QG.Scalar.Measurements.Stations.Writing.StationAppliedProduct
import QG.Scalar.Measurements.Stations.Writing.StationCopyWork

/-! Work comparison for copy insertions under the installed product. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Compare the common conjugated insertion sum with the individually conjugated
copy insertions. -/
theorem StationCopies.workChange {c : Constants} {x : Realized c} {K Y : Hilbert}
    {ι α : Type} [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P : StationCopies x Z) (R : Split x.H K Y) (row : α → ι) (hr : Function.Injective row)
    (G : α → ℝ → Op Y) (M : α → ℝ) (a : ℝ)
    (ha : ∀ i s, (G i s).adjoint = -G i s) (hb : ∀ i s, ‖G i s‖ ≤ M i)
    (hp : ∀ i j, i ≠ j → ∀ s t, StationEquipmentApart R (G i s) (G j t))
    (U : α → ℝ → Unitary Y Y) (hu : ∀ i, StationSolution (G i) a (U i))
    (A : α → Op Y) (hA : ∀ i j, i ≠ j → ∀ s, StationEquipmentApart R (G i s) (A j))
    (t : ℝ) (V : Unitary Y Y) {C D B δ ε : ℝ}
    (hU : StationWeylCost (originalSectors x) R (unitaryOp V) C)
    (hΔ : StationColumnChange x R ((P.common.install R).left.pull (unitaryOp V))
      (Finset.univ.toList.map (fun i => ((P.own (row i)).install R).left.pull
        (unitaryOp (U i t)))).prod δ)
    (hB : (∑ i, ‖A i‖) ≤ B)
    (hD : StationWeylCost (originalSectors x) R (∑ i, A i) D)
    (hε : StationColumnChange x R ((P.common.install R).left.pull (∑ i, A i))
      (stationCopyDrive R (P.own ∘ row) A) ε) :
    StationColumnChange x R ((P.common.install R).left.pull (pullOp V (∑ i, A i)))
      (stationCopyDrive R (P.own ∘ row) (fun i => pullOp (U i t) (A i)))
      (B*δ + ε*(1+C) + δ*(1+C)*((B+D)*(1+C))) := by
  obtain ⟨_, W, hW, hConjugation⟩ := P.insertions R row hr G M a ha hb hp U hu A hA t
  rw [← hW] at hΔ
  have hWork := P.common.work hU hΔ hD hε
  rw [hConjugation] at hWork
  have hSumNorm : ‖∑ i, A i‖ ≤ B := (norm_sum_le _ _).trans hB
  have hDriveNorm : ‖stationCopyDrive R (P.own ∘ row) A‖ ≤ B := by
    unfold stationCopyDrive
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) hB)
    intro i _
    exact pullNorm ((P.own (row i)).install R).left.toOperation (A i)
  have hCost : 0 ≤ 1 + C := add_nonneg zero_le_one hU.1
  refine hWork.mono (add_le_add ?_ ?_)
  · exact add_le_add (mul_le_mul_of_nonneg_right hDriveNorm hΔ.1) le_rfl
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΔ.1 hCost)
    exact mul_le_mul_of_nonneg_right (add_le_add hSumNorm le_rfl) hCost

end QG.Scalar.Measurements.Stations
