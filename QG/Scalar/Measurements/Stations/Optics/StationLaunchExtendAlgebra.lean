import QG.Scalar.Measurements.Stations.Pulses.StationArrayMix

/-! Zero extension followed by the inverse radial mixing. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows
open private ArrayFibre arrayRadialIndex arrayRadialMatrix from QG.Scalar.Measurements.Stations.Pulses.StationArrayMix
open private passiveBlocks from QG.Scalar.Measurements.Stations.Readout.StationPassiveRadial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {N : ℕ} {k : Scale N}

theorem stationLaunch_inverse_apply (A : Layout k) (f : k.Ports → Amp) (j : A.Ports) :
    (∑ i, stationArrayMixMatrix A j i • f i) =
      ∑ r, A.mixing j.2.1 j.2.2 j.1.1 (A.select r) • f ((r,j.1.2),j.2) := by
  let E : k.Ports ≃ Fin k.rows × ArrayFibre k := Equiv.prodAssoc _ _ _
  calc
    _ = ∑ u : Fin k.rows × ArrayFibre k, stationArrayMixMatrix A j (E.symm u) • f (E.symm u) := by
      exact Fintype.sum_equiv E _ _ (fun i => by rw [E.symm_apply_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [stationArrayMixMatrix,arrayRadialMatrix,Matrix.submatrix_apply,id_eq,
        passiveBlocks,arrayRadialIndex,Layout.writtenPort,E,Equiv.prodAssoc,
        Equiv.coe_fn_mk,Equiv.symm_mk,ite_smul,zero_smul]
      exact Finset.sum_ite_eq Finset.univ (j.1.2,j.2)
        (fun u : ArrayFibre k => A.mixing u.2.1 u.2.2 j.1.1 (A.select r) • f ((r,u.1),u.2)) |>.trans
          (by simp)

/-- The written axes are recovered pointwise after selecting the raw rows. -/
theorem stationLaunch_inverse_selected (A : Layout k) (f : k.Ports → Amp) (i : k.Ports) :
    A.selected (fun j => ∑ r, A.mixing j.2.1 j.2.2 j.1.1 (A.select r) •
      f ((r,j.1.2),j.2)) i = f i := by
  let M := stationArrayMixMatrix A
  simp_rw [← stationLaunch_inverse_apply A f]
  rw [← stationArrayMixMatrix_selected]
  change (∑ j, M j i • (∑ l, M j l • f l)) = f i
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have h (l : k.Ports) : (∑ j, M j i * M j l) = (1 : Matrix k.Ports k.Ports ℝ) i l := by
    rw [← stationArrayMixMatrix_orthogonal A, Matrix.mul_apply]
    rfl
  simp_rw [← Finset.sum_smul,h,Matrix.one_apply,ite_smul,one_smul,zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end QG.Scalar.Measurements.Stations
